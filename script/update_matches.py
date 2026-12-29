#!/usr/bin/env python3
"""Hands-free updater for GameScript matches.json using Gemini REST API + Google Search grounding.

Pure Python standard library (zero pip dependencies).
Features:
- Compact prompt (sends only existing result IDs/titles — never asks Gemini to re-echo old results).
- Safe Python merge of `newResults` (deduped by `id`) + existing `results`, sorted newest-first.
- Double-layer JSON parsing with one lightweight syntax-repair retry (`responseMimeType: application/json`).
- Strict schema validation & copy compliance checks before writing matches.json.
"""

from __future__ import annotations

import copy
import datetime as dt
import json
import os
import re
import sys
import urllib.error
import urllib.request
from pathlib import Path
from zoneinfo import ZoneInfo

SYDNEY_TZ = ZoneInfo("Australia/Sydney")
MATCHES_PATH = Path("matches.json")
MODEL = os.environ.get("GEMINI_MODEL", "gemini-helium").strip() or "gemini-helium"

ALLOWED_SPORTS = {"BBL", "WBBL", "Cricket-INTL", "Test", "ODI", "T20I", "NRL", "NRLW", "AFL", "A-League", "NFL", "NBA"}
SPORT_CASE_MAP = {
    "bbl": "BBL",
    "wbbl": "WBBL",
    "cricket-intl": "Cricket-INTL",
    "cricket intl": "Cricket-INTL",
    "international": "Cricket-INTL",
    "internationals": "Cricket-INTL",
    "test": "Cricket-INTL",
    "odi": "Cricket-INTL",
    "t20i": "Cricket-INTL",
    "nrl": "NRL",
    "nrlw": "NRLW",
    "afl": "AFL",
    "a-league": "A-League",
    "aleague": "A-League",
    "nfl": "NFL",
    "nba": "NBA",
}
DATE_SUFFIX_RE = re.compile(r"-\d{4}-\d{2}-\d{2}$")


def base_match_id(raw_id: object) -> str:
    if not isinstance(raw_id, str):
        return ""
    return DATE_SUFFIX_RE.sub("", raw_id.strip().lower())
ISO_OFFSET_RE = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\+(10|11):00$")
SLUG_RE = re.compile(r"^[a-z0-9-]+$")

# Strict content guard: reject any output containing genuine gambling/wagering/bookmaker terms
# (tightened stems & context-aware rules to avoid harmless sports false positives)
BANNED_PATTERNS = [
    re.compile(r"\bgambl(?:e|ed|er|ers|es|ing)\b", re.I),
    re.compile(r"\bwager(?:s|ed|ing)?\b", re.I),
    re.compile(r"\bbet(?:s|ting|tor|tors)?\b", re.I),
    re.compile(r"\bbook(?:ie|ies|maker|makers)\b", re.I),
    re.compile(r"(?<!against the )(?<!at )\bodds\b", re.I),
    re.compile(r"\bstak(?:e|ed|ing)\b", re.I),
    re.compile(r"\bpayouts?\b", re.I),
    re.compile(r"\bbankrolls?\b", re.I),
    re.compile(r"\bparlays?\b", re.I),
    re.compile(r"\bsame\s+game\s+multis?\b", re.I),
    re.compile(r"\bSGM\b", re.I),
    re.compile(r"\bpromo(?:s|code|codes|\s+(?:code|codes|offer|offers|bet|bets))\b", re.I),
    re.compile(r"\bpromotional\s+(?:offer|offers|code|codes|bet|bets|credit|credits)\b", re.I),
    re.compile(r"\bbonus\s+(?:bet|bets|cash|credit|credits|offer|offers|code|codes|funds|back)\b", re.I),
    re.compile(r"\bdeposit\s+(?:bonus|code|codes|match|offer|offers)\b", re.I),
    re.compile(r"\bsign[- ]?up\s+bonus\b", re.I),
    re.compile(r"\b(?:betting|wagering|gambling|licensed)\s+operators?\b", re.I),
    re.compile(r"\bpunters?\b", re.I),
    re.compile(r"\bTAB\b"),
    re.compile(r"\bSportsbet\b", re.I),
    re.compile(r"\bLadbrokes\b", re.I),
    re.compile(r"\bBet365\b", re.I),
    re.compile(r"\bNeds\b", re.I),
    re.compile(r"\bPointsBet\b", re.I),
    re.compile(r"\bBlueBet\b", re.I),
    re.compile(r"\bDabble\b", re.I),
    re.compile(r"\bUnibet\b", re.I),
    re.compile(r"\bBetr\b", re.I),
    re.compile(r"\bPlayUp\b", re.I),
    re.compile(r"\bguaranteed\s+(?:win|wins|winner|hit|hits|profit|payout|return|returns|money|cash|lock)\b", re.I),
    re.compile(r"\bguarantee(?:s|d)?\s+(?:a\s+)?(?:win|hit|profit|payout|return|money|cash)\b", re.I),
    re.compile(r"\b(?:odds|line|market|bookmaker|sportsbook)\s+pricing\b|\bpricing\s+error\b", re.I),
    re.compile(r"\$\d+", re.I),
]

BBL_BANNED_TOTAL_RE = re.compile(
    r"\b(match total|over\s+\d+\.?\d*\s*runs|under\s+\d+\.?\d*\s*runs|powerplay|power surge)\b",
    re.I,
)


def summarize_existing_results(results: list[dict]) -> str:
    if not results:
        return "(none yet)"
    lines = []
    for r in results:
        lines.append(
            f"- {r.get('id')} | {r.get('startIso')} | {r.get('league')} | {r.get('match')}"
        )
    return "\n".join(lines)


def is_match_confirmed(m: dict) -> bool:
    """Return True only when a match has genuinely transitioned to confirmed (locked)."""
    if not isinstance(m, dict):
        return False
    ds = str(m.get("defaultStage", "")).strip().lower()
    sg = str(m.get("statusGroup", "")).strip().lower()
    if ds != "confirmed" and sg != "confirmed":
        return False
    confirmed = (m.get("stages") or {}).get("confirmed")
    return isinstance(confirmed, dict) and bool(confirmed.get("reads"))


def split_existing_matches(matches: list[dict], results: list[dict]) -> tuple[list[dict], list[dict]]:
    """Partition active matches into (locked_matches, editable_matches)."""
    finished_ids = {base_match_id(r.get("id")) for r in results if r.get("id")}
    locked: list[dict] = []
    editable: list[dict] = []
    for m in matches:
        if base_match_id(m.get("slug")) in finished_ids or is_match_confirmed(m):
            locked.append(m)
        else:
            editable.append(m)
    return locked, editable


def summarize_match_list(matches: list[dict], empty_msg: str) -> str:
    if not matches:
        return empty_msg
    lines = []
    for m in matches:
        reads_summary = ", ".join(
            f"{rd.get('player')} ({rd.get('angle')})"
            for rd in (m.get("stages", {}).get(m.get("defaultStage", "early"), {}).get("reads") or [])
        )
        lines.append(
            f"- {m.get('slug')} | {m.get('startIso')} | {m.get('sport')} | "
            f"{m.get('teamA')} vs {m.get('teamB')} | reads: {reads_summary}"
        )
    return "\n".join(lines)


def build_prompt(now_syd: dt.datetime, existing: dict) -> str:
    slate_str = now_syd.strftime("%a %d %b %Y").replace(" 0", " ")
    time_str = now_syd.strftime("%Y-%m-%d %H:%M %Z (%z)")
    locked_matches, editable_matches = split_existing_matches(
        existing.get("matches", []), existing.get("results", [])
    )
    locked_matches_summary = summarize_match_list(locked_matches, "(none locked)")
    editable_matches_summary = summarize_match_list(editable_matches, "(none currently awaiting confirmation)")
    existing_results_summary = summarize_existing_results(existing.get("results", []))

    return f"""You are the automated data updater for GameScript (gamescript.com.au), an independent Australian sports previews & player-stat reads website.

Current Sydney time: {time_str}
Target slateDate string: "{slate_str}"

Task (use Google Search grounding to check real, live, up-to-date information):
1. Check real upcoming fixtures for the next 24 to 48 hours across: BBL, WBBL, Cricket-INTL (Australia, England, and India men's Tests, ODIs, T20Is), NRL, NRLW, AFL, A-League, NFL, NBA.
   - BBL, WBBL, Cricket-INTL, NRL, NRLW, AFL, A-League: Include ALL matches starting within the next 24 hours (no marquee filter).
   - NBA and NFL: Include ALL matches starting within the next 24 hours if there are 5 or fewer; if a slate has more than 5, include up to 5 prioritizing nationally televised / primetime / best combined-record matchups (so big 10-14 game slates stay well within output and timeout limits).
   - DO NOT re-generate or include any LOCKED/confirmed match listed below inside "matches" (saves tokens; Python preserves locked cards automatically until they move to "newResults").
   - Keep inactive/off-season sports empty — NEVER invent fake or placeholder matches.
2. For each upcoming match, check if the toss / bat flip or final confirmed team sheet / starting XI / lineups have been announced.
   - If NOT yet confirmed, still pending, or delayed, "defaultStage" and "statusGroup" MUST stay "early" with an honest updated timestamp (NEVER set "confirmed" or highlight the Post-Toss / Confirmed tab for provisional reads). Do NOT fabricate confirmed XIs.
   - If clearly confirmed, set "defaultStage": "confirmed" and "statusGroup": "confirmed".
3. Check if any previously active match listed below has FINISHED cleanly with verified player stats.
   - Return ONLY newly completed, verified results inside "newResults" (usually []).
   - Do NOT repeat any result ID already listed in "Already logged results".
   - NEVER fabricate a hit/miss or backdate results.

Return ONLY a single valid JSON object with EXACTLY these 3 top-level keys (do NOT echo old results):
{{
  "slateDate": "{slate_str}",
  "matches": [ ... ],
  "newResults": [ ... ]
}}

Strict GameScript Rules:
- Return ONLY raw JSON (no markdown fences, no commentary, no trailing commas).
- Keep every "script" concise (1-2 punchy sentences) and every "rationale" short (1 brief sentence).
- ZERO mentions of gambling, betting, wagering, bookmakers, odds, stakes, payouts, bonus bets, promo labels, operators, or meta-omission phrases.
- ZERO dollar signs ($) or "guaranteed" phrasing.
Sport-by-Sport Analysis Playbooks (public-safe wording only; apply strictly when building reads & scripts):
- Cricket-INTL (AU, ENG, IND men's Tests, ODIs, T20Is): Single stage ONLY ("stages": {{"early": ...}}, omit "confirmed"). Output 1-2 standalone high-conviction player/match stat reads per match (no forced 4-leg combo, no post-toss churn; mark any late withdrawal as "Void" if needed). Use "Standalone Reads" / "Key Player Reads" wording only. Factor pitch wear/seam/spin, venue records, series context, and weather.
- BBL & WBBL: Bat flip is 30 minutes before scheduled start time (e.g., 6:45 pm AEDT for a 7:15 pm AEDT match, with final playing XIs confirmed ~25 min before start / ~6:50 pm AEDT). NEVER claim 18:30 / 45 minutes early. ALWAYS a 4-leg player core (1 batter + 1 bowler per team). Full-match stats only (e.g., "15+ Runs", "20+ Runs", "1+ Wicket"). NO match totals, NO phase-specific props (Powerplay/Power Surge/overs ranges). Evaluate boundary dimensions (<60m square = boundary risk), pitch/new-ball swing (fade openers vs swing/green deck; target openers on flat decks; watch #3 squeeze), venue-specific player splits ("course & distance"), dew/humidity for 2nd innings, frontline death-over bowlers (overs 16-20) over economical middle-overs finger-spinners, never lower-order batters (#5-7), and no H2H double-dipping.
- NFL: 2-4 positively correlated legs riding ONE clear game script (avoid contradictory RB smash + inflated same-team passing unless chasing). Check Friday status report and official 90-min inactives. Check dome vs outdoor wind (15-20+ mph compresses passing/kicking and boosts rushing/short routes). Prioritize target share, route participation, snap %, red-zone touches, opponent defensive splits (rush yds/gm vs pass yds/gm allowed — don't force RB rushing volume into a top run defense), and major O-line injuries (shift to quick checkdowns/RB receptions).
- NBA: 2-4 correlated legs built around 1-2 high-usage players and ONE clear game script (avoid stacking competing volume on 3+ stars on the same team). Check early injury/back-to-back rest status and confirmed starters / late scratches (~30 min pre-tip). Factor on/off usage boosts, pace + opponent defensive profile (rim protection, perimeter 3PT allowed, rebounding), and blowout risk (10+ pt spreads = avoid late-game full-match overs for stars who may sit the 4th quarter; watch back-to-back / 3-in-4 travel fatigue).
- A-League: 3-5 positively correlated legs built around ONE clear script (shootout vs dominant control). Check confirmed starting XIs (~60 min pre-kickoff), missing CBs/GKs/#6s, set-piece/penalty takers, ACL/travel fatigue (Perth/NZ flights), 30°C+ heat (slower 1H, open 2H), rain/wind, last 5 home/away xG/xGA (not misleading scorelines), 2nd-half goal skew, referee/derby friction, and per-90 Shots/SoT & Fouls (last 5-10 starts only, avoiding players subbed at ~60').
- NRL: Anytime Try Scorer, H2H / Pick Your Own Line, Pick Your Own Over Total, plus optional "projectedScorelines" array (Top 5). ZERO Try Assists, Run Metres, or Tackles.
- NRLW: 70-minute format, no 6-again rule. Anytime Try Scorer + H2H / Line only. ZERO match totals and ZERO projectedScorelines.
- "sport" and "league" MUST use exact case: "BBL", "WBBL", "Cricket-INTL", "NRL", "NRLW", "AFL", "A-League", "NFL", "NBA".
- For "stages.confirmed", "diffNote" MUST be a single punchy, mobile-first "What changed?" sentence (e.g., "Smith is opening after the toss, so his projected runs moved up." or "No late XI changes — core 4-leg read holds unchanged."). Do not prefix it with "Post-Toss Update:".
- All "startIso" fields MUST be ISO-8601 strings ending with "+11:00" (AEDT) or "+10:00" (AEST), e.g., "2026-12-29T19:15:00+11:00".
- Match schema keys: "slug", "sport", "leagueLabel", "teamA", "teamB", "shortA", "shortB", "startIso", "venue", "defaultStage", "statusGroup", "isSample" (false), "anglePreview", "stages".
- TOKEN-SAVING SINGLE-STAGE RULE: For unconfirmed "early" matches (and all "Cricket-INTL" matches), output ONLY "stages": {{"early": ...}} and omit "stages.confirmed" (or set it to null). Only populate "stages.confirmed" once toss/inactives/XIs are genuinely confirmed and "defaultStage" is "confirmed".
- Each stage keys: "badgeText", "updated", "diffNote" (string or null), "script", "conditions" (list of 2-4 {{"label", "value"}}), "reads" (list of {{"player", "team", "angle", "rationale"}}).
- newResults item keys: "id", "startIso", "league", "match", "venue", "hits", "legCount", "outcome" ("Hit" or "1 Leg Short" etc.), "note", "legs" (list of {{"text", "hit": true/false}}).

LOCKED / confirmed matches (DO NOT output, re-generate, or modify these in "matches" — Python preserves them verbatim; ONLY add an entry to "newResults" using the exact same slug as "id" if a locked match has finished with verified final stats):
{locked_matches_summary}

Unconfirmed / editable matches (check if toss/inactives are now confirmed or if any have finished):
{editable_matches_summary}

Already logged results (DO NOT re-return or duplicate these):
{existing_results_summary}
"""


def call_gemini_rest(
    prompt: str,
    api_key: str,
    *,
    use_search: bool = True,
    temperature: float = 0.15,
    json_mode: bool = False,
    timeout: int = 180,
) -> str:
    url = f"https://generativelanguage.googleapis.com/v1beta/models/{MODEL}:generateContent?key={api_key}"
    gen_config: dict = {
        "temperature": temperature,
        "maxOutputTokens": 16384,
    }
    if json_mode:
        gen_config["responseMimeType"] = "application/json"

    payload: dict = {
        "contents": [{"parts": [{"text": prompt}]}],
        "generationConfig": gen_config,
    }
    if use_search:
        payload["tools"] = [{"google_search": {}}]

    req = urllib.request.Request(
        url,
        data=json.dumps(payload).encode("utf-8"),
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            body = json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as e:
        err_text = e.read().decode("utf-8", errors="replace")[:500]
        raise RuntimeError(f"Gemini API HTTP {e.code}: {err_text}") from e

    candidates = body.get("candidates") or []
    if not candidates:
        raise RuntimeError(f"Gemini API returned no candidates: {str(body)[:500]}")
    parts = (candidates[0].get("content") or {}).get("parts") or []
    text = "".join(p.get("text", "") for p in parts).strip()
    if not text:
        raise RuntimeError("Gemini API returned empty text response.")
    return text


def extract_json_text(raw: str) -> str:
    cleaned = raw.strip()
    fence_match = re.search(r"```(?:json)?\s*(\{[\s\S]*\})\s*```", cleaned)
    if fence_match:
        return fence_match.group(1).strip()
    start = cleaned.find("{")
    end = cleaned.rfind("}")
    if start == -1 or end == -1 or end <= start:
        raise ValueError("No JSON object found in model output.")
    return cleaned[start : end + 1]


def parse_json_with_repair(raw_text: str, api_key: str) -> dict:
    candidate_str = extract_json_text(raw_text)
    try:
        return json.loads(candidate_str)
    except json.JSONDecodeError as err:
        lo = max(0, err.pos - 160)
        hi = min(len(candidate_str), err.pos + 160)
        snippet = candidate_str[lo:hi].replace("\n", "\\n")
        print(
            f"JSON parse failed ({err.msg} at line {err.lineno} col {err.colno}): ...{snippet}...",
            file=sys.stderr,
            flush=True,
        )
        print("Attempting one lightweight JSON syntax-repair call...", flush=True)
        repair_prompt = (
            "Fix the JSON syntax error in the following text and return ONLY valid JSON. "
            "Do not add commentary, markdown fences, or alter factual content.\n\n"
            f"Error: {err.msg} at line {err.lineno}, column {err.colno}\n\n"
            f"Broken JSON:\n{candidate_str}"
        )
        repaired_raw = call_gemini_rest(
            repair_prompt,
            api_key,
            use_search=False,
            temperature=0.0,
            json_mode=True,
            timeout=60,
        )
        repaired_str = extract_json_text(repaired_raw)
        return json.loads(repaired_str)


def parse_iso_timestamp(iso_str: str) -> dt.datetime:
    return dt.datetime.fromisoformat(iso_str)


def merge_results(existing_results: list[dict], new_results: list[dict]) -> list[dict]:
    """Merge newResults (deduped by id) into existing_results, preserving all prior entries sorted newest-first."""
    by_id: dict[str, dict] = {}
    for item in existing_results:
        item_id = item.get("id")
        if item_id:
            by_id[item_id] = item
    for item in new_results:
        item_id = item.get("id")
        if item_id and item_id not in by_id:
            by_id[item_id] = item
    merged = list(by_id.values())
    merged.sort(key=lambda r: parse_iso_timestamp(str(r["startIso"])), reverse=True)
    return merged


def merge_matches(
    existing_matches: list[dict],
    incoming_matches: list[dict],
    merged_results: list[dict],
) -> list[dict]:
    """Merge incoming matches while strictly freezing any already-confirmed card.

    Rules:
    - Any match whose slug is in merged_results is considered finished and removed from active matches.
    - Any existing match where is_match_confirmed() is True is preserved verbatim (never overwritten).
    - Unconfirmed existing matches can transition to confirmed once (when toss/inactives land).
    - New upcoming matches are appended cleanly.
    - Output is sorted chronologically by startIso ascending (None/TBC last).
    """
    finished_ids = {base_match_id(r.get("id")) for r in merged_results if r.get("id")}
    locked_by_slug: dict[str, dict] = {}
    for m in existing_matches:
        slug = m.get("slug")
        if slug and is_match_confirmed(m) and base_match_id(slug) not in finished_ids:
            locked_by_slug[slug] = copy.deepcopy(m)

    merged_by_slug: dict[str, dict] = dict(locked_by_slug)
    for inc in incoming_matches:
        if not isinstance(inc, dict):
            continue
        slug = inc.get("slug")
        if not slug:
            continue
        if base_match_id(slug) in finished_ids:
            print(f"Skipping finished match '{slug}' from active feed (already in results).", flush=True)
            continue
        if slug in locked_by_slug:
            print(f"Preserving locked confirmed card '{slug}' verbatim (ignoring overwrite).", flush=True)
            continue
        merged_by_slug[slug] = inc

    def _sort_key(m: dict) -> tuple[int, float, str]:
        iso = m.get("startIso")
        if not iso:
            return (1, float("inf"), str(m.get("teamA") or ""))
        try:
            return (0, parse_iso_timestamp(str(iso)).timestamp(), str(m.get("teamA") or ""))
        except Exception:
            return (1, float("inf"), str(m.get("teamA") or ""))

    return sorted(merged_by_slug.values(), key=_sort_key)


def check_compliance(obj: dict) -> None:
    blob = json.dumps(obj, ensure_ascii=False)
    for pat in BANNED_PATTERNS:
        m = pat.search(blob)
        if m:
            raise ValueError(f"Compliance guard blocked banned term matching {pat.pattern!r}: {m.group(0)!r}")


def validate_stage(stage: dict, label: str, sport: str) -> None:
    for key in ("badgeText", "updated", "script", "conditions", "reads"):
        if key not in stage:
            raise ValueError(f"{label}: missing required key '{key}'")
    if not isinstance(stage["conditions"], list):
        raise ValueError(f"{label}: 'conditions' must be a list")
    for cond in stage["conditions"]:
        if not isinstance(cond, dict) or "label" not in cond or "value" not in cond:
            raise ValueError(f"{label}: invalid condition item {cond!r}")
    if not isinstance(stage["reads"], list) or not stage["reads"]:
        raise ValueError(f"{label}: 'reads' must be a non-empty list")
    for read in stage["reads"]:
        for rk in ("player", "team", "angle", "rationale"):
            if not isinstance(read.get(rk), str) or not read[rk].strip():
                raise ValueError(f"{label}: invalid read field '{rk}' in {read!r}")
        if sport in ("BBL", "WBBL"):
            market = f"{read['player']} {read['angle']}"
            if BBL_BANNED_TOTAL_RE.search(market):
                raise ValueError(f"{label}: disallowed BBL/WBBL total/phase market in {market!r}")


def normalize_sport(val: object) -> object:
    if not isinstance(val, str):
        return val
    key = val.strip().lower()
    return SPORT_CASE_MAP.get(key, val.strip())


def normalize_match(m: dict) -> None:
    if not isinstance(m, dict):
        return
    if "sport" in m:
        m["sport"] = normalize_sport(m["sport"])
    if isinstance(m.get("defaultStage"), str):
        m["defaultStage"] = m["defaultStage"].strip().lower()
    if isinstance(m.get("statusGroup"), str):
        m["statusGroup"] = m["statusGroup"].strip().lower()


def normalize_result(r: dict) -> None:
    if not isinstance(r, dict):
        return
    if "league" in r:
        r["league"] = normalize_sport(r["league"])


def normalize_payload(data: dict) -> None:
    if not isinstance(data, dict):
        return
    for m in data.get("matches") or []:
        normalize_match(m)
    for r in data.get("results") or []:
        normalize_result(r)


def validate_result_item(r: dict, lbl: str) -> None:
    for k in ("id", "startIso", "league", "match", "venue", "hits", "legCount", "outcome", "note", "legs"):
        if k not in r:
            raise ValueError(f"{lbl}: missing key '{k}'")
    if r["league"] not in ALLOWED_SPORTS:
        raise ValueError(f"{lbl}: invalid league '{r['league']}'")
    if not ISO_OFFSET_RE.match(str(r["startIso"])):
        raise ValueError(f"{lbl}: startIso must use +10:00 or +11:00 offset, got '{r['startIso']}'")
    if not isinstance(r["legs"], list) or not r["legs"]:
        raise ValueError(f"{lbl}: 'legs' must be a non-empty list")
    calc_hits = sum(1 for leg in r["legs"] if leg.get("hit") is True)
    if calc_hits != r["hits"] or len(r["legs"]) != r["legCount"]:
        raise ValueError(
            f"{lbl}: leg math mismatch (declared {r['hits']}/{r['legCount']}, actual {calc_hits}/{len(r['legs'])})"
        )


def validate_payload(data: dict, existing_results: list[dict]) -> None:
    if not isinstance(data, dict):
        raise ValueError("Root payload must be a JSON object.")
    normalize_payload(data)
    for top_key in ("slateDate", "matches", "results"):
        if top_key not in data:
            raise ValueError(f"Missing top-level key '{top_key}'.")
    if not isinstance(data["slateDate"], str) or not data["slateDate"].strip():
        raise ValueError("'slateDate' must be a non-empty string.")
    if not isinstance(data["matches"], list):
        raise ValueError("'matches' must be a list.")
    if not isinstance(data["results"], list):
        raise ValueError("'results' must be a list.")

    seen_slugs = set()
    for i, m in enumerate(data["matches"]):
        lbl = f"matches[{i}]"
        for k in (
            "slug",
            "sport",
            "leagueLabel",
            "teamA",
            "teamB",
            "shortA",
            "shortB",
            "startIso",
            "venue",
            "defaultStage",
            "statusGroup",
            "anglePreview",
            "stages",
        ):
            if k not in m:
                raise ValueError(f"{lbl}: missing key '{k}'")
        if not SLUG_RE.match(m["slug"]):
            raise ValueError(f"{lbl}: invalid slug '{m['slug']}'")
        if m["slug"] in seen_slugs:
            raise ValueError(f"{lbl}: duplicate slug '{m['slug']}'")
        seen_slugs.add(m["slug"])
        if m["sport"] not in ALLOWED_SPORTS:
            raise ValueError(f"{lbl}: invalid sport '{m['sport']}'")
        if m["startIso"] is not None and not ISO_OFFSET_RE.match(str(m["startIso"])):
            raise ValueError(f"{lbl}: startIso must use +10:00 or +11:00 offset, got '{m['startIso']}'")
        if m["defaultStage"] not in ("early", "confirmed"):
            raise ValueError(f"{lbl}: defaultStage must be 'early' or 'confirmed'")
        if m["statusGroup"] not in ("early", "confirmed"):
            raise ValueError(f"{lbl}: statusGroup must be 'early' or 'confirmed'")
        if m["sport"] == "NRLW" and m.get("projectedScorelines"):
            raise ValueError(f"{lbl}: NRLW must not include projectedScorelines")
        stages = m["stages"]
        if not isinstance(stages, dict) or not isinstance(stages.get("early"), dict):
            raise ValueError(f"{lbl}: stages must include valid 'early' dict")
        validate_stage(stages["early"], f"{lbl}.stages.early", m["sport"])
        conf_stage = stages.get("confirmed")
        if m["defaultStage"] == "confirmed":
            if not isinstance(conf_stage, dict):
                raise ValueError(f"{lbl}: defaultStage='confirmed' requires valid stages.confirmed")
            validate_stage(conf_stage, f"{lbl}.stages.confirmed", m["sport"])
        elif conf_stage is not None:
            if not isinstance(conf_stage, dict):
                raise ValueError(f"{lbl}: stages.confirmed must be a dict or null")
            validate_stage(conf_stage, f"{lbl}.stages.confirmed", m["sport"])

    existing_ids = {r.get("id") for r in existing_results if r.get("id")}
    new_ids = set()
    for i, r in enumerate(data["results"]):
        lbl = f"results[{i}]"
        validate_result_item(r, lbl)
        if r["id"] in new_ids:
            raise ValueError(f"{lbl}: duplicate result id '{r['id']}'")
        new_ids.add(r["id"])

    missing = existing_ids - new_ids
    if missing:
        raise ValueError(f"Refusing to overwrite: existing result IDs were dropped: {sorted(missing)}")



def main() -> int:
    if not MATCHES_PATH.exists():
        print(f"ERROR: {MATCHES_PATH} not found.", file=sys.stderr, flush=True)
        return 1

    existing = json.loads(MATCHES_PATH.read_text(encoding="utf-8"))

    if "--validate-only" in sys.argv:
        validate_payload(existing, existing.get("results", []))
        check_compliance(existing)
        print(
            f"DRY-RUN OK: {len(existing['matches'])} match(es), "
            f"{len(existing['results'])} result(s) passed schema & compliance checks."
        )
        return 0

    api_key = os.environ.get("GEMINI_API_KEY", "").strip()
    if not api_key:
        print("ERROR: GEMINI_API_KEY environment variable is not set.", file=sys.stderr, flush=True)
        return 1

    now_syd = dt.datetime.now(SYDNEY_TZ)
    print(f"Running GameScript update for {now_syd.isoformat()} using model={MODEL}", flush=True)

    prompt = build_prompt(now_syd, existing)
    try:
        raw_text = call_gemini_rest(prompt, api_key, use_search=True, temperature=0.15)
        model_delta = parse_json_with_repair(raw_text, api_key)

        if not isinstance(model_delta, dict):
            raise ValueError("Model output must be a JSON object.")
        if "slateDate" not in model_delta or "matches" not in model_delta:
            raise ValueError("Model output missing 'slateDate' or 'matches'.")

        new_results_raw = model_delta.get("newResults", [])
        if new_results_raw is None:
            new_results_raw = []
        if not isinstance(new_results_raw, list):
            raise ValueError("'newResults' must be a list.")

        for i, nr in enumerate(new_results_raw):
            normalize_result(nr)
            validate_result_item(nr, f"newResults[{i}]")

        check_compliance({
            "slateDate": model_delta["slateDate"],
            "matches": model_delta["matches"],
            "newResults": new_results_raw,
        })

        merged_results = merge_results(existing.get("results", []), new_results_raw)
        merged_matches = merge_matches(
            existing.get("matches", []),
            model_delta["matches"],
            merged_results,
        )
        candidate = {
            "slateDate": model_delta["slateDate"],
            "matches": merged_matches,
            "results": merged_results,
        }
        validate_payload(candidate, existing.get("results", []))
    except Exception as exc:
        print(f"UPDATE ABORTED (existing matches.json preserved): {exc}", file=sys.stderr, flush=True)
        return 1

    new_json = json.dumps(candidate, indent=2, ensure_ascii=False) + "\n"
    old_json = MATCHES_PATH.read_text(encoding="utf-8")
    if new_json == old_json:
        print("No changes detected in matches.json.", flush=True)
        return 0

    MATCHES_PATH.write_text(new_json, encoding="utf-8")
    print(
        f"Updated matches.json: slateDate={candidate['slateDate']!r}, "
        f"matches={len(candidate['matches'])}, results={len(candidate['results'])} "
        f"(+{len(candidate['results']) - len(existing.get('results', []))} new)",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
