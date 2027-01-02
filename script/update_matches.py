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
import html as html_lib
import gzip
import argparse
import json
import unicodedata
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
try:
    MAIN_THINKING_BUDGET = int(os.environ.get("GEMINI_THINKING_BUDGET", "1024"))
except ValueError:
    MAIN_THINKING_BUDGET = 1024

ALLOWED_SPORTS = {"BBL", "WBBL", "Cricket-INTL", "Test", "ODI", "T20I", "NRL", "NRLW", "AFL", "A-League", "NFL", "NBA", "Combined", "Cross-Match"}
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

ALEAGUE_BANNED_STAT_RE = re.compile(
    r"\b(chances?\s+created|key\s+pass(?:es)?|big\s+chances?|tackles?\s+won|interceptions?|progressive\s+pass(?:es)?)\b",
    re.I,
)

STALE_LOCKED_HOURS = 5

SPORT_DURATION_MINUTES: dict[str, int] = {
    "A-League": 135,
    "NBA": 165,
    "NRL": 150,
    "NRLW": 150,
    "AFL": 180,
    "NFL": 210,
    "BBL": 240,
    "WBBL": 240,
    "T20I": 240,
    "ODI": 510,
    "Test": 510,
    "Cricket-INTL": 510,
}


def get_match_clock_state(m: dict, now_syd: dt.datetime) -> str:
    """Return 'upcoming', 'live', or 'awaiting' based on typical per-sport duration past startIso."""
    iso = m.get("startIso")
    if not iso:
        return "upcoming"
    try:
        start_dt = parse_iso_timestamp(str(iso))
    except Exception:
        return "upcoming"
    elapsed_min = (now_syd - start_dt).total_seconds() / 60.0
    if elapsed_min < 0:
        return "upcoming"
    sport = str(m.get("sport") or "")
    duration_min = SPORT_DURATION_MINUTES.get(sport, 180)
    return "awaiting" if elapsed_min >= duration_min else "live"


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
    """Return True when a match has transitioned to confirmed (locked), supporting both full and lean formats."""
    if not isinstance(m, dict):
        return False
    ds = str(m.get("defaultStage", "")).strip().lower()
    sg = str(m.get("statusGroup", "")).strip().lower()
    if ds != "confirmed" and sg != "confirmed":
        return False
    stages = m.get("stages") or {}
    confirmed = stages.get("confirmed")
    early = stages.get("early")
    return (isinstance(confirmed, dict) and bool(confirmed.get("reads"))) or (
        isinstance(early, dict) and bool(early.get("reads"))
    )


def is_match_stale(m: dict, now_syd: dt.datetime, hours: float = STALE_LOCKED_HOURS) -> bool:
    """Return True if a match's startIso is more than `hours` before now_syd."""
    iso = m.get("startIso")
    if not iso:
        return False
    try:
        start_dt = parse_iso_timestamp(str(iso))
        return (now_syd - start_dt).total_seconds() > hours * 3600
    except Exception:
        return False


CONFIRM_GRACE_MINUTES = 90


def has_match_started(match: dict, now_syd: dt.datetime | None = None) -> bool:
    """Return True if a match's scheduled startIso has already passed."""
    iso = match.get("startIso")
    if not iso:
        return False
    ref = now_syd or dt.datetime.now(SYDNEY_TZ)
    try:
        return parse_iso_timestamp(str(iso)) <= ref
    except Exception:
        return False


def is_in_confirm_grace(match: dict, now_syd: dt.datetime | None = None) -> bool:
    """Return True if an unconfirmed match is started but still within the post-start grace window."""
    if is_match_confirmed(match):
        return False
    iso = match.get("startIso")
    if not iso:
        return False
    ref = now_syd or dt.datetime.now(SYDNEY_TZ)
    try:
        start_dt = parse_iso_timestamp(str(iso))
        elapsed = ref - start_dt
        return dt.timedelta(0) <= elapsed <= dt.timedelta(minutes=CONFIRM_GRACE_MINUTES)
    except Exception:
        return False


def split_existing_matches(
    matches: list[dict],
    results: list[dict],
    now_syd: dt.datetime | None = None,
) -> tuple[list[dict], list[dict]]:
    """Partition active matches into (locked_matches, editable_matches).

    Already-confirmed matches, finished matches, and started matches past the
    post-start grace window are strictly locked. Unconfirmed ('early') started
    matches within CONFIRM_GRACE_MINUTES stay editable so late-indexed toss/XIs
    can upgrade them to 'confirmed' (merge_matches still blocks silent drops).
    """
    finished_ids = {base_match_id(r.get("id")) for r in results if r.get("id")}
    ref = now_syd or dt.datetime.now(SYDNEY_TZ)
    locked: list[dict] = []
    editable: list[dict] = []
    for m in matches:
        if (
            base_match_id(m.get("slug")) in finished_ids
            or is_match_confirmed(m)
            or (has_match_started(m, ref) and not is_in_confirm_grace(m, ref))
        ):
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
            for rd in (
                (m.get("stages") or {}).get(m.get("defaultStage", "early"))
                or (m.get("stages") or {}).get("early")
                or {}
            ).get("reads") or []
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
        existing.get("matches", []), existing.get("results", []), now_syd
    )
    stale_locked_matches = [m for m in locked_matches if is_match_stale(m, now_syd)]
    active_locked_matches = [m for m in locked_matches if not is_match_stale(m, now_syd)]
    stale_locked_summary = summarize_match_list(stale_locked_matches, "(none stale)")
    locked_matches_summary = summarize_match_list(active_locked_matches, "(none locked)")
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
2. Confirmation upgrades (focus ONLY on BBL/WBBL and NRL/NRLW):
   - BBL & WBBL: bat flip is ~30 minutes before start. When within 35 minutes of start, actively run targeted searches for official match centres (e.g. `cricket.com.au "<Team A>" "<Team B>" "bat flip" OR "playing XI"` and `espncricinfo "<Team A>" "<Team B>" toss`). Once tossed/final XIs are confirmed, set "defaultStage": "confirmed" and "statusGroup": "confirmed".
   - NRL & NRLW: under 2026 rules, final 19-player lineups confirm 90 minutes before kick-off (check window ~85 minutes out gives NRL.com time to publish). Once final teams are published, set "defaultStage": "confirmed" and "statusGroup": "confirmed".
   - NBA, NFL, AFL, A-League, and Cricket-INTL: do NOT require flipping to "confirmed" — keep the card updated with an honest timestamp and set "whatChanged" if a key injury/lineup change altered a pick.
   - If NOT yet confirmed, keep "defaultStage" and "statusGroup" as "early" with an honest updated timestamp. NEVER fabricate confirmed XIs or final teams.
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
- Keep every "script" concise (1-2 punchy sentences) and every "rationale" short (1 brief sentence). NEVER put live in-game scores or in-progress player stats (e.g., "already past 30 points late in the 3Q") inside pre-game "reads" rationales.
- ALWAYS include the "form" key on every read you generate/refresh: a concise, verified 1-line stat (max 60 chars, factual only, e.g. "Last 5: 4/5 hit · avg 24.6 pts" or "Last 5: 3/5 hit · 9 sixes"). Use web search to confirm recent game logs; set "form": "" ONLY if recent stats are genuinely unavailable — never invent numbers.
- ZERO mentions of gambling, betting, wagering, bookmakers, odds, stakes, payouts, bonus bets, promo labels, operators, or meta-omission phrases.
- ZERO dollar signs ($) or "guaranteed" phrasing.
Sport-by-Sport Analysis Playbooks (public-safe wording only; apply strictly when building reads & scripts):
- Cricket-INTL (AU, ENG, IND men's Tests, ODIs, T20Is): Single stage ONLY ("stages": {{"early": ...}}, omit "confirmed"). Output 1-2 standalone high-conviction player/match stat reads per match (no forced 4-leg same-game combo, no post-toss churn; mark any late withdrawal as "Void" if needed). For Test matches where same-game combinations are unavailable, set "readType" to "first-innings" (1st innings combo) or "standalone" (individual reads). Factor pitch wear/seam/spin, venue records, series context, and weather.
- BBL & WBBL: Bat flip is 30 minutes before scheduled start time (e.g., 6:45 pm AEDT for a 7:15 pm AEDT match, with final playing XIs confirmed ~25 min before start / ~6:50 pm AEDT). NEVER claim 18:30 / 45 minutes early. ALWAYS a 4-leg player core (1 batter + 1 bowler per team). Full-match stats only (e.g., "15+ Runs", "20+ Runs", "1+ Wicket"). NO match totals, NO phase-specific props (Powerplay/Power Surge/overs ranges). Evaluate boundary dimensions (<60m square = boundary risk), pitch/new-ball swing (fade openers vs swing/green deck; target openers on flat decks; watch #3 squeeze), venue-specific player splits ("course & distance"), dew/humidity for 2nd innings, frontline death-over bowlers (overs 16-20) over economical middle-overs finger-spinners, never lower-order batters (#5-7), and no H2H double-dipping.
- NFL: 2-4 positively correlated legs riding ONE clear game script (avoid contradictory RB smash + inflated same-team passing unless chasing). Check Friday status report and official 90-min inactives. Check dome vs outdoor wind (15-20+ mph compresses passing/kicking and boosts rushing/short routes). Prioritize target share, route participation, snap %, red-zone touches, opponent defensive splits (rush yds/gm vs pass yds/gm allowed — don't force RB rushing volume into a top run defense), and major O-line injuries (shift to quick checkdowns/RB receptions).
- NBA: 2-4 correlated legs built around 1-2 high-usage players and ONE clear game script (avoid stacking competing volume on 3+ stars on the same team). ALWAYS verify via web search that EVERY player is currently on that exact team roster in the 2026–27 season (NOT traded, retired, waived, or out long-term) before finalizing legs. Check early injury/back-to-back rest status and confirmed starters / late scratches (~30 min pre-tip). Factor on/off usage boosts, pace + opponent defensive profile (rim protection, perimeter 3PT allowed, rebounding), and blowout risk (10+ pt spreads = avoid late-game full-match overs for stars who may sit the 4th quarter; watch back-to-back / 3-in-4 travel fatigue).
- A-League: 3 distinct, non-redundant, high-probability TEAM/MATCH angles ONLY (NO player props — eliminates DNP/squad voids; NO longshot flyers or exact scores). Set "player" to "Match" (for match-level angles) or the exact team name (for team-level angles). STRICT NON-REDUNDANCY: Never stack mathematically overlapping legs in the same match — NEVER combine Team Win + Over 2.5 Goals + Team Over 1.5 Goals; NEVER combine Match Over 2.5 + Team Over 1.5, Over 1.5 + Over 2.5, Team 1+ Goal + Both Teams to Score, or Team 1+ Goal + Team Over 1.5. Allow AT MOST ONE full-time goal-total/BTTS angle per match. Pick ONE high-probability angle from each of these 3 distinct categories: (1) Result: "Win" or "Win or Draw" (Double Chance); (2) ONE full-time scoring angle: "Over 1.5 Goals", "Over 2.5 Goals", team "Over 1.5 Goals", or "Both Teams to Score"; (3) ONE independent angle: "First Half Over 0.5 Goals", "Match 8+ Corners" (or team "4+ Corners"), or "Match 3+ Cards" (or team "1+ Card"). Keep clean ".5" phrasing ("Over 1.5 Goals", "Over 2.5 Goals", "First Half Over 0.5 Goals"). Base the script on confirmed team news, missing CBs/GKs/#6s, travel/heat conditions, and last 5 home/away xG/xGA and scoring trends.
- NRL: Anytime Try Scorer, H2H / Pick Your Own Line, Pick Your Own Over Total, plus optional "projectedScorelines" array (Top 5). ZERO Try Assists, Run Metres, or Tackles.
- NRLW: 70-minute format, no 6-again rule. Anytime Try Scorer + H2H / Line only. ZERO match totals and ZERO projectedScorelines.
- "sport" and "league" MUST use exact case: "BBL", "WBBL", "Cricket-INTL", "NRL", "NRLW", "AFL", "A-League", "NFL", "NBA".
- For "stages.confirmed", "diffNote" MUST be a single punchy, mobile-first "What changed?" sentence (e.g., "Smith is opening after the toss, so his projected runs moved up." or "No late XI changes — core 4-leg read holds unchanged."). Do not prefix it with "Post-Toss Update:".
- All "startIso" fields MUST be ISO-8601 strings ending with "+11:00" (AEDT) or "+10:00" (AEST), e.g., "2026-12-29T19:15:00+11:00".
- Match schema keys: "slug", "sport", "leagueLabel", "readType" (one of "same-game", "first-innings", "standalone", "exact-score", "single" — allow 1-2 "standalone" reads whenever no genuinely correlated same-game script stands out), "teamA", "teamB", "shortA", "shortB", "startIso", "venue", "defaultStage", "statusGroup", "isSample" (false), "anglePreview", "stages".
- LEAN SINGLE-CARD CONFIRMATION RULE: For unconfirmed "early" matches (and all "Cricket-INTL" matches), output ONLY "stages": {{"early": ...}} and omit "stages.confirmed". When lineups/toss confirm with NO leg changes, do NOT regenerate a duplicate "stages.confirmed" object — simply set "defaultStage": "confirmed", "statusGroup": "confirmed", and a concise "confirmationNote" (e.g., "Lineups confirmed: no changes, read stands." or "Post-toss confirmed: no changes, read stands." for Cricket). Only provide "stages.confirmed" + "whatChanged" (one punchy sentence) if a leg actually needs to change.
- Each stage keys: "badgeText", "updated" (human-readable Sydney time like "Updated 7:28 pm AEDT" — NEVER a raw ISO-8601 timestamp), "diffNote" (string or null), "script", "conditions" (list of 2-4 {{"label", "value"}}), "reads" (list of {{"player", "team", "angle", "rationale", "form"}}).
- newResults item keys: "id", "startIso", "league", "readType" (same allowed values), "match", "venue", "hits" (active hits excluding void legs), "legCount" (active non-void leg count), "outcome" ("Hit", "1 Leg Short", "X Legs Short", or "Void" if all legs void), "note", "legs" (list of {{"text", "hit": true/false}} or optional {{"text", "hit": false, "void": true, "voidReason": "<short factual reason>"}} — use void for cricket "Did not face a ball" / "Did not bat", NRL/AFL "Injured 1st half" / "Did not play", A-League/NBA/NFL "Did not play", or "Match abandoned").

STALE PAST LOCKED MATCHES (>5h past kickoff — MUST settle into "newResults" now using the exact same slug as "id"; if a single niche stat is unavailable in standard box scores or the player exited early, mark that leg hit: false with an honest note rather than leaving the match stuck as upcoming):
{stale_locked_summary}

LOCKED / confirmed matches (DO NOT output, re-generate, or modify these in "matches" — Python preserves them verbatim; ONLY add an entry to "newResults" using the exact same slug as "id" if a locked match has finished with verified final stats):
{locked_matches_summary}

Unconfirmed / editable matches (check if toss/inactives are now confirmed or if any have finished):
{editable_matches_summary}

Already logged results (DO NOT re-return or duplicate these):
{existing_results_summary}
"""


def format_usage_metadata(body: dict, label: str = "main") -> str | None:
    """Format Gemini usageMetadata into one concise log line, or None if missing."""
    if not isinstance(body, dict):
        return None
    usage = body.get("usageMetadata")
    if not isinstance(usage, dict) or not usage:
        return None
    prompt_t = usage.get("promptTokenCount", 0)
    output_t = usage.get("candidatesTokenCount", 0)
    thoughts_t = usage.get("thoughtsTokenCount", 0)
    total_t = usage.get("totalTokenCount", 0)
    return (
        f"Token usage ({label}): "
        f"prompt={prompt_t}, output={output_t}, thoughts={thoughts_t}, total={total_t}"
    )


def call_gemini_rest(
    prompt: str,
    api_key: str,
    *,
    use_search: bool = True,
    temperature: float = 0.15,
    json_mode: bool = False,
    timeout: int = 180,
    label: str = "main",
    thinking_budget: int | None = None,
) -> str:
    url = f"https://generativelanguage.googleapis.com/v1beta/models/{MODEL}:generateContent?key={api_key}"
    gen_config: dict = {
        "temperature": temperature,
        "maxOutputTokens": 16384,
    }
    if json_mode:
        gen_config["responseMimeType"] = "application/json"
    if thinking_budget is not None and thinking_budget >= 0:
        gen_config["thinkingConfig"] = {"thinkingBudget": int(thinking_budget)}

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
        if e.code == 400 and thinking_budget is not None and "thinking" in err_text.lower():
            print(
                f"Model rejected thinkingConfig ({label}); retrying cleanly without thinkingConfig...",
                flush=True,
            )
            return call_gemini_rest(
                prompt,
                api_key,
                use_search=use_search,
                temperature=temperature,
                json_mode=json_mode,
                timeout=timeout,
                label=label,
                thinking_budget=None,
            )
        raise RuntimeError(f"Gemini API HTTP {e.code}: {err_text}") from e

    usage_line = format_usage_metadata(body, label=label)
    if usage_line:
        print(usage_line, flush=True)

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


def try_local_json_repair(raw: str) -> dict | None:
    """Attempt lightweight, string-aware pure-Python JSON syntax repair before calling the API.

    Handles:
    - Trailing commas before '}' or ']'
    - Stray/extra closing '}' or ']' (e.g., before ',"newResults"')
    - Missing closing '}' or ']' when mismatched delimiter appears (e.g., '...}]}}],"newResults"')
    Returns a parsed dict with expected top-level keys ('matches' or 'slateDate'), or None.
    """
    if not raw or not isinstance(raw, str):
        return None

    # Pass 1: strip trailing commas outside strings
    no_trailing = re.sub(r",(?=\s*[}\]])", "", raw)
    candidates: list[str] = [no_trailing]

    # Pass 2: targeted stray-closer cleanup before ,"newResults" AND between match objects (,{"slug":...)
    targeted = re.sub(r'(\]\}\})\s*[}\]]\s*(,\s*"newResults")', r"\1\2", no_trailing)
    if targeted != no_trailing:
        candidates.append(targeted)
    targeted_nr = re.sub(r'\][}\]]+(,\s*"newResults")', r"]\1", no_trailing)
    if targeted_nr != no_trailing:
        candidates.append(targeted_nr)
    # Match objects end with reads array ']' + early '}' + stages '}' + match '}' (3 braces total).
    # Gemini occasionally emits an extra '}' (4+ braces) before ',{"slug":'
    targeted_slug = re.sub(r'(\]\}\})\s*\}+\s*(,\s*\{\s*"slug"\s*:)', r"\1\2", no_trailing)
    if targeted_slug != no_trailing:
        candidates.append(targeted_slug)
    # Also try dropping 1 extra '}' from '}]}}}' -> '}]}}' (when reads sits inside 2-level stage/match)
    targeted_slug_2 = re.sub(r'(\]\}\})\s*\}\s*(,\s*\{\s*"slug"\s*:)', r"\1\2", no_trailing)
    if targeted_slug_2 != no_trailing:
        candidates.append(targeted_slug_2)
    targeted_slug_3 = re.sub(r'(\]\}\}\})\s*\}+\s*(,\s*\{\s*"slug"\s*:)', r"\1\2", no_trailing)
    if targeted_slug_3 != no_trailing:
        candidates.append(targeted_slug_3)
    # Try fixing missing comma between objects/arrays: '}{' -> '},{' and '}] {' -> '}],{'
    missing_comma = re.sub(r'(\})(\s*\{\s*"(?:slug|player|id)"\s*:)', r"\1,\2", no_trailing)
    if missing_comma != no_trailing:
        candidates.append(missing_comma)
        candidates.append(re.sub(r'(\]\}\}\})\s*\}+\s*(,\s*\{\s*"slug"\s*:)', r"\1\2", missing_comma))

    # Pass 3: stack-aware delimiter balancer (handles missing or stray '}' / ']')
    out: list[str] = []
    stack: list[str] = []
    in_str = False
    esc = False
    pair = {"{": "}", "[": "]"}

    for ch in no_trailing:
        if in_str:
            out.append(ch)
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
            continue

        if ch == '"':
            in_str = True
            out.append(ch)
        elif ch in ("{", "["):
            stack.append(pair[ch])
            out.append(ch)
        elif ch in ("}", "]"):
            if not stack:
                # Extra stray closer at root level — drop it
                continue
            if stack[-1] == ch:
                stack.pop()
                out.append(ch)
            elif ch in stack:
                # Missing intermediate closer(s) — close them until matched
                while stack and stack[-1] != ch:
                    out.append(stack.pop())
                if stack and stack[-1] == ch:
                    stack.pop()
                out.append(ch)
            else:
                # Stray mismatched closer not open anywhere on stack — drop it
                continue
        else:
            out.append(ch)

    while stack:
        out.append(stack.pop())
    candidates.append("".join(out))

    for cand in candidates:
        try:
            parsed = json.loads(cand)
        except json.JSONDecodeError:
            continue
        if isinstance(parsed, dict) and ("matches" in parsed or "slateDate" in parsed):
            return parsed

    # Pass 4: iterative error-position micro-repair (max 16 surgical steps, zero tokens)
    iter_str = no_trailing
    for _ in range(16):
        try:
            parsed = json.loads(iter_str)
            if isinstance(parsed, dict) and ("matches" in parsed or "slateDate" in parsed):
                return parsed
            break
        except json.JSONDecodeError as e:
            pos = e.pos
            msg = e.msg or ""
            prev_win = iter_str[max(0, pos - 24) : pos]
            next_win = iter_str[pos : min(len(iter_str), pos + 24)]
            mutated = False
            # Case A: stray extra '}' or ']' just before a comma or another closer
            if ("Expecting property name" in msg or "Expecting value" in msg or "Extra data" in msg):
                brace_idx = iter_str.rfind("}", max(0, pos - 16), pos)
                if brace_idx != -1:
                    iter_str = iter_str[:brace_idx] + iter_str[brace_idx + 1 :]
                    mutated = True
            # Case B: missing comma between adjacent JSON values/objects
            elif "Expecting ',' delimiter" in msg:
                # If preceded by '}' and followed by '{' or '"', insert ','
                if prev_win.rstrip().endswith(("}", "]", '"')) and next_win.lstrip().startswith(("{", "[", '"')):
                    iter_str = iter_str[:pos] + "," + iter_str[pos:]
                    mutated = True
                else:
                    # Sometimes an extra '}' shifted nesting — try removing one preceding '}'
                    brace_idx = iter_str.rfind("}", max(0, pos - 16), pos)
                    if brace_idx != -1:
                        iter_str = iter_str[:brace_idx] + iter_str[brace_idx + 1 :]
                        mutated = True
            if not mutated:
                break
    return None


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
        local_repaired = try_local_json_repair(candidate_str)
        if local_repaired is not None:
            print("Local Python JSON repair succeeded — skipped paid repair API call.", flush=True)
            return local_repaired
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
            label="repair",
            thinking_budget=0,
        )
        repaired_str = extract_json_text(repaired_raw)
        return json.loads(repaired_str)


def parse_iso_timestamp(iso_str: str) -> dt.datetime:
    return dt.datetime.fromisoformat(iso_str)


_NON_FINAL_PATTERNS = (
    "match not started",
    "not yet started",
    "has not started",
    "hasn't started",
    "scheduled for",
    "in progress",
    "yet to begin",
    "yet to start",
    "starts at",
    "first ball at",
    "tip-off at",
    "kick-off at",
    "kickoff at",
    "game has not begun",
    "match has not begun",
)


def _is_non_final_settlement(result_obj: dict) -> str | None:
    """Return a rejection reason if a settlement object describes an unstarted/live match."""
    if not isinstance(result_obj, dict):
        return "Settlement payload is not a JSON object"
    if result_obj.get("notFinal") is True:
        return str(result_obj.get("reason") or "Match has not finished yet").strip()
    note_low = str(result_obj.get("note") or "").lower()
    for pat in _NON_FINAL_PATTERNS:
        if pat in note_low:
            return f"Note indicates non-final match ({pat!r})"
    legs = result_obj.get("legs") or []
    all_void = bool(legs) and all(bool(l.get("void")) for l in legs if isinstance(l, dict))
    for l in legs:
        if not isinstance(l, dict):
            continue
        txt_low = str(l.get("text") or "").lower()
        vr_low = str(l.get("voidReason") or "").lower()
        for pat in _NON_FINAL_PATTERNS:
            if pat in txt_low or pat in vr_low:
                return f"Leg indicates non-final match ({pat!r})"
    if str(result_obj.get("outcome") or "").lower() == "void" or all_void:
        combined = " ".join([
            note_low,
            " ".join(str(l.get("text") or "").lower() for l in legs if isinstance(l, dict)),
            " ".join(str(l.get("voidReason") or "").lower() for l in legs if isinstance(l, dict)),
        ])
        valid_void_tokens = ("did not play", "did not bat", "did not face", "abandoned", "washout", "washed out", "cancelled", "canceled", "postponed", "no result", "dnp", "dnb", "injured")
        if not any(tok in combined for tok in valid_void_tokens):
            return "All-void result lacks a valid abandonment/DNP reason"
    return None


def merge_results(existing_results: list[dict], new_results: list[dict]) -> list[dict]:
    """Merge newResults (deduped by id) into existing_results, preserving all prior entries sorted newest-first."""
    by_id: dict[str, dict] = {}
    for item in existing_results:
        item_id = item.get("id")
        if item_id:
            by_id[item_id] = item
    for item in new_results:
        item_id = item.get("id")
        if not item_id or item_id in by_id:
            continue
        nf_reason = _is_non_final_settlement(item)
        if nf_reason:
            print(f"SKIPPED non-final result '{item_id}': {nf_reason}", flush=True)
            continue
        by_id[item_id] = item
    merged = list(by_id.values())
    merged.sort(key=lambda r: parse_iso_timestamp(str(r["startIso"])), reverse=True)
    return merged


def merge_matches(
    existing_matches: list[dict],
    incoming_matches: list[dict],
    merged_results: list[dict],
    now_syd: dt.datetime | None = None,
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
    existing_by_slug: dict[str, dict] = {m["slug"]: m for m in existing_matches if isinstance(m, dict) and m.get("slug")}
    locked_by_slug: dict[str, dict] = {}
    grace_by_slug: dict[str, dict] = {}
    for m in existing_matches:
        slug = m.get("slug")
        if not slug or base_match_id(slug) in finished_ids:
            continue
        if is_match_confirmed(m):
            locked_by_slug[slug] = copy.deepcopy(m)
        elif has_match_started(m, now_syd):
            if is_in_confirm_grace(m, now_syd):
                grace_by_slug[slug] = copy.deepcopy(m)
            else:
                locked_by_slug[slug] = copy.deepcopy(m)
        if (slug in locked_by_slug or slug in grace_by_slug) and now_syd is not None and is_match_stale(m, now_syd):
            print(
                f"WARNING: Stale locked match '{slug}' ({m.get('startIso')}) is >{STALE_LOCKED_HOURS}h past kickoff "
                f"and still missing from newResults — preserved pending settlement.",
                file=sys.stderr,
                flush=True,
            )

    # Always seed merged_by_slug with ALL unfinished existing matches (locked, grace-window, AND future unstarted)
    # so an empty/partial Gemini response (e.g. midnight rollover) can never silently drop upcoming fixtures.
    merged_by_slug: dict[str, dict] = {}
    for m in existing_matches:
        slug = m.get("slug")
        if slug and base_match_id(slug) not in finished_ids:
            merged_by_slug[slug] = copy.deepcopy(m)
    merged_by_slug.update(locked_by_slug)
    merged_by_slug.update(grace_by_slug)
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
        prev = existing_by_slug.get(slug)
        inc_flagged_conf = (
            str(inc.get("defaultStage", "")).strip().lower() == "confirmed"
            or str(inc.get("statusGroup", "")).strip().lower() == "confirmed"
        )
        if slug in grace_by_slug and not inc_flagged_conf:
            print(f"Preserving started early card '{slug}' verbatim inside grace window (incoming not confirmed).", flush=True)
            continue
        if prev and inc_flagged_conf:
            # Support lean confirmation: flip existing early card to confirmed without losing reads/script
            inc_stages = inc.get("stages") or {}
            prev_stages = copy.deepcopy(prev.get("stages") or {})
            has_inc_conf = isinstance(inc_stages.get("confirmed"), dict) and bool(inc_stages["confirmed"].get("reads"))
            has_inc_early = isinstance(inc_stages.get("early"), dict) and bool(inc_stages["early"].get("reads"))
            if not has_inc_conf and not has_inc_early and isinstance(prev_stages.get("early"), dict):
                updated_card = copy.deepcopy(prev)
                updated_card["defaultStage"] = "confirmed"
                updated_card["statusGroup"] = "confirmed"
                for k in ("confirmationNote", "whatChanged", "anglePreview"):
                    if inc.get(k):
                        updated_card[k] = inc[k]
                merged_by_slug[slug] = updated_card
                continue
        if prev and prev.get("editorPick") and not inc.get("editorPick"):
            inc = copy.deepcopy(inc)
            inc["editorPick"] = copy.deepcopy(prev["editorPick"])
        if prev:
            for lk in ("liveUpdates", "liveNote", "liveUpdatedAt"):
                if lk in prev and lk not in inc:
                    inc = copy.deepcopy(inc)
                    inc[lk] = copy.deepcopy(prev[lk])
            prev_stages = prev.get("stages") or {}
            inc_stages = inc.get("stages") or {}
            for st_key, inc_st in inc_stages.items():
                prev_st = prev_stages.get(st_key)
                if not isinstance(inc_st, dict) or not isinstance(prev_st, dict):
                    continue
                prev_reads = prev_st.get("reads") or []
                inc_reads = inc_st.get("reads") or []
                prev_by_key = {
                    (str(r.get("player") or "").strip().lower(), str(r.get("angle") or "").strip().lower()): r
                    for r in prev_reads if isinstance(r, dict)
                }
                for ri, r_inc in enumerate(inc_reads):
                    if not isinstance(r_inc, dict):
                        continue
                    r_prev = prev_by_key.get((str(r_inc.get("player") or "").strip().lower(), str(r_inc.get("angle") or "").strip().lower()))
                    if r_prev is None and ri < len(prev_reads) and isinstance(prev_reads[ri], dict):
                        r_prev = prev_reads[ri]
                    if r_prev:
                        for lrk in ("liveStat", "liveState"):
                            if lrk in r_prev and lrk not in r_inc:
                                r_inc[lrk] = r_prev[lrk]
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
        if read.get("form") is not None and not isinstance(read.get("form"), str):
            raise ValueError(f"{label}: optional read field 'form' must be a string in {read!r}")
        if read.get("liveStat") is not None and not isinstance(read.get("liveStat"), str):
            raise ValueError(f"{label}: optional read field 'liveStat' must be a string in {read!r}")
        if read.get("liveState") is not None and str(read.get("liveState")).strip().lower() not in ("", "pending", "live", "hit", "miss", "void"):
            raise ValueError(f"{label}: invalid optional read field 'liveState' in {read!r}")
        if sport in ("BBL", "WBBL"):
            market = f"{read['player']} {read['angle']}"
            if BBL_BANNED_TOTAL_RE.search(market):
                raise ValueError(f"{label}: disallowed BBL/WBBL total/phase market in {market!r}")
        if sport == "A-League":
            market = f"{read['player']} {read['angle']}"
            if ALEAGUE_BANNED_STAT_RE.search(market):
                raise ValueError(f"{label}: disallowed niche A-League stat in {market!r}")


def normalize_sport(val: object) -> object:
    if not isinstance(val, str):
        return val
    key = val.strip().lower()
    return SPORT_CASE_MAP.get(key, val.strip())


def format_syd_updated_label(raw: object) -> str:
    """Convert any raw ISO-8601 timestamp in stage.updated to human-readable 'Updated h:mm am/pm AEDT'."""
    s = str(raw or "").strip()
    if not s:
        return s
    stripped = re.sub(r"^updated\s+", "", s, flags=re.I).strip()
    if re.match(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}", stripped):
        try:
            d = parse_iso_timestamp(stripped).astimezone(SYDNEY_TZ)
            return f"Updated {d.strftime('%-I:%M %p %Z').replace(' AM ', ' am ').replace(' PM ', ' pm ')}"
        except Exception:
            return s
    return s


def normalize_match(m: dict) -> None:
    if not isinstance(m, dict):
        return
    if "sport" in m:
        m["sport"] = normalize_sport(m["sport"])
    if isinstance(m.get("defaultStage"), str):
        m["defaultStage"] = m["defaultStage"].strip().lower()
    if isinstance(m.get("statusGroup"), str):
        m["statusGroup"] = m["statusGroup"].strip().lower()
    stages = m.get("stages")
    if isinstance(stages, dict):
        for st_obj in stages.values():
            if isinstance(st_obj, dict) and "updated" in st_obj:
                st_obj["updated"] = format_syd_updated_label(st_obj.get("updated"))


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


def is_leg_void(leg: dict) -> bool:
    return isinstance(leg, dict) and bool(leg.get("void"))


def compute_result_tally(r: dict) -> tuple[int, int, int]:
    """Return (active_hits, active_total, void_count) excluding voided legs from totals."""
    legs = r.get("legs") or []
    void_count = sum(1 for leg in legs if is_leg_void(leg))
    active_total = len(legs) - void_count
    active_hits = sum(1 for leg in legs if not is_leg_void(leg) and leg.get("hit") is True)
    return active_hits, active_total, void_count


def format_result_badge_text(outcome: str, void_count: int) -> str:
    if outcome == "Pending":
        return "PENDING"
    if outcome == "Void" or void_count > 0:
        return "VOID"
    return outcome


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
    calc_hits, active_total, _void_count = compute_result_tally(r)
    if calc_hits != r["hits"] or active_total != r["legCount"]:
        raise ValueError(
            f"{lbl}: leg math mismatch (declared {r['hits']}/{r['legCount']}, actual {calc_hits}/{active_total} active)"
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
        if conf_stage is not None:
            if not isinstance(conf_stage, dict):
                raise ValueError(f"{lbl}: stages.confirmed must be a dict or null")
            validate_stage(conf_stage, f"{lbl}.stages.confirmed", m["sport"])
        elif m["defaultStage"] == "confirmed":
            # Lean confirmed-no-changes mode: valid stages.early with non-empty reads is sufficient
            if not (isinstance(stages.get("early"), dict) and bool(stages["early"].get("reads"))):
                raise ValueError(f"{lbl}: defaultStage='confirmed' requires valid stages.confirmed or stages.early")

    editor_picks = data.get("editorPicks")
    if editor_picks is not None:
        if not isinstance(editor_picks, list):
            raise ValueError("'editorPicks' must be a list if present")
        for i, ep in enumerate(editor_picks):
            validate_result_item(ep, f"editorPicks[{i}]")
            check_compliance(ep)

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




SITE_URL = "https://gamescript.com.au"
BUY_COFFEE_URL = "https://buymeacoffee.com/AustraliaVotes"
PAYPAL_URL = "https://paypal.me/paulyt86"
CONTACT_EMAIL = "hello@gamescript.com.au"

STATIC_CSS = """
:root {
  --bg: #090d16;
  --bg-elevated: #0f1626;
  --card: #121b2e;
  --card-hover: #17223a;
  --border: rgba(148, 163, 184, 0.14);
  --border-strong: rgba(148, 163, 184, 0.24);
  --text: #f8fafc;
  --text-secondary: #cbd5e1;
  --muted: #8b9bb4;
  --emerald: #10b981;
  --emerald-bright: #34d399;
  --emerald-soft: rgba(16, 185, 129, 0.12);
  --emerald-border: rgba(16, 185, 129, 0.34);
  --amber: #f59e0b;
  --amber-soft: rgba(245, 158, 11, 0.12);
  --amber-border: rgba(245, 158, 11, 0.32);
  --radius: 16px;
  --radius-sm: 12px;
  --font: -apple-system, BlinkMacSystemFont, "Inter", "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
}
*, *::before, *::after { box-sizing: border-box; margin: 0; padding: 0; }
html { background: var(--bg); color: var(--text); font-family: var(--font); scroll-behavior: smooth; -webkit-font-smoothing: antialiased; }
body {
  background: radial-gradient(ellipse 80% 420px at 50% -120px, rgba(16, 185, 129, 0.14), transparent 70%), var(--bg);
  min-height: 100vh; line-height: 1.5; color: var(--text);
}
a { color: inherit; text-decoration: none; }
.topbar {
  position: sticky; top: 0; z-index: 50;
  background: rgba(9, 13, 22, 0.88); backdrop-filter: blur(14px);
  border-bottom: 1px solid var(--border);
}
.topbar-inner {
  max-width: 820px; margin: 0 auto; padding: 12px 16px;
  display: flex; align-items: center; justify-content: space-between; gap: 10px;
}
.brand { display: inline-flex; align-items: center; gap: 9px; font-weight: 800; font-size: 1.05rem; letter-spacing: -0.02em; }
.brand-mark {
  width: 28px; height: 28px; border-radius: 9px;
  background: linear-gradient(135deg, #10b981, #14b8a6);
  display: inline-flex; align-items: center; justify-content: center;
}
.brand-text span { color: var(--emerald-bright); }
.nav-right { display: flex; align-items: center; gap: 7px; }
.nav-pill {
  font-size: 0.74rem; font-weight: 700; color: var(--text-secondary);
  background: rgba(255, 255, 255, 0.04); border: 1px solid var(--border);
  padding: 5px 10px; border-radius: 999px; transition: border-color .15s, background .15s;
}
.nav-pill:hover { border-color: var(--emerald-border); background: var(--emerald-soft); color: var(--text); }
.age-pill {
  font-size: 0.7rem; font-weight: 800; color: var(--muted);
  border: 1px solid var(--border); border-radius: 999px; padding: 4px 8px;
}
.main { max-width: 820px; margin: 0 auto; padding: 18px 16px 40px; }
.back-row { display: flex; flex-wrap: wrap; gap: 10px; margin-bottom: 14px; font-size: 0.8rem; color: var(--muted); }
.back-row a:hover { color: var(--emerald-bright); }
.hero {
  background: var(--card); border: 1px solid var(--border); border-radius: var(--radius);
  padding: 18px; margin-bottom: 14px;
}
.hero-top { display: flex; align-items: center; justify-content: space-between; gap: 8px; flex-wrap: wrap; margin-bottom: 10px; }
.league-pill {
  font-size: 0.68rem; font-weight: 800; text-transform: uppercase; letter-spacing: 0.04em;
  color: var(--emerald-bright); background: var(--emerald-soft); border: 1px solid var(--emerald-border);
  padding: 3px 9px; border-radius: 999px;
}
.badge-hit { font-size: 0.72rem; font-weight: 800; color: #062118; background: var(--emerald-bright); padding: 3px 10px; border-radius: 999px; white-space: nowrap; flex-shrink: 0; }
.badge-miss { font-size: 0.72rem; font-weight: 800; color: #fde68a; background: var(--amber-soft); border: 1px solid var(--amber-border); padding: 3px 10px; border-radius: 999px; white-space: nowrap; flex-shrink: 0; }
.badge-void { font-size: 0.72rem; font-weight: 800; color: #FCD34D; background: rgba(245, 158, 11, 0.14); border: 1px solid rgba(245, 158, 11, 0.42); padding: 3px 10px; border-radius: 999px; white-space: nowrap; flex-shrink: 0; }
.read-idx.void { color: #F59E0B; background: rgba(245, 158, 11, 0.14); border-color: rgba(245, 158, 11, 0.4); }
.leg-icon-void { color: #F59E0B; font-weight: 900; flex-shrink: 0; width: 16px; text-align: center; }
.archive-leg.void { color: #FDE68A; }
.void-pill { display: inline-flex; align-items: center; gap: 4px; font-size: 0.62rem; font-weight: 800; letter-spacing: 0.04em; text-transform: uppercase; color: #FCD34D; background: rgba(245, 158, 11, 0.14); border: 1px solid rgba(245, 158, 11, 0.38); padding: 1px 6px; border-radius: 999px; margin-left: 6px; vertical-align: middle; }
.sport-cricket { --sport-accent: #EC4899; --sport-tint: rgba(236,72,153,0.12);  --sport-border: rgba(236,72,153,0.44);  --sport-ink: #2A0A1A; }
.sport-nrl     { --sport-accent: #22C55E; --sport-tint: rgba(34,197,94,0.12);  --sport-border: rgba(34,197,94,0.44);  --sport-ink: #052212; }
.sport-afl     { --sport-accent: #EF4444; --sport-tint: rgba(239,68,68,0.12);  --sport-border: rgba(239,68,68,0.44);  --sport-ink: #ffffff; }
.sport-aleague { --sport-accent: #EAB308; --sport-tint: rgba(234,179,8,0.12);  --sport-border: rgba(234,179,8,0.46);  --sport-ink: #1f1702; }
.sport-nba     { --sport-accent: #F97316; --sport-tint: rgba(249,115,22,0.12); --sport-border: rgba(249,115,22,0.44); --sport-ink: #1f0e02; }
.sport-nfl     { --sport-accent: #3B82F6; --sport-tint: rgba(59,130,246,0.12); --sport-border: rgba(59,130,246,0.46); --sport-ink: #ffffff; }
.sport-pill { display: inline-flex; align-items: center; gap: 5px; color: var(--sport-accent, var(--emerald-bright)); background: var(--sport-tint, var(--emerald-soft)); border: 1px solid var(--sport-border, var(--emerald-border)); }
.sport-card-accent { border-left: 3px solid var(--sport-accent, var(--emerald)); }
.sport-icon { display: inline-flex; align-items: center; justify-content: center; flex-shrink: 0; line-height: 0; }
.badge-stage { font-size: 0.72rem; font-weight: 700; color: var(--text-secondary); background: rgba(148,163,184,0.12); padding: 3px 10px; border-radius: 999px; }
h1 { font-size: 1.45rem; font-weight: 800; letter-spacing: -0.02em; line-height: 1.25; margin-bottom: 8px; }
.meta { font-size: 0.8rem; color: var(--muted); }
.panel {
  background: var(--card); border: 1px solid var(--border); border-radius: var(--radius);
  padding: 16px 18px; margin-bottom: 14px;
}
.panel h2 { font-size: 0.96rem; font-weight: 800; margin-bottom: 10px; display: flex; align-items: center; justify-content: space-between; gap: 8px; }
.panel-badge { font-size: 0.7rem; font-weight: 700; color: var(--emerald-bright); background: var(--emerald-soft); border: 1px solid var(--emerald-border); padding: 2px 8px; border-radius: 999px; }
.script-text { font-size: 0.92rem; color: var(--text-secondary); line-height: 1.55; margin-bottom: 12px; }
.diff-box {
  background: rgba(16, 185, 129, 0.08); border: 1px solid var(--emerald-border); border-left: 3px solid var(--emerald);
  border-radius: 10px; padding: 10px 12px; margin-bottom: 12px; font-size: 0.84rem; color: #d1fae5;
}
.diff-label { display: block; font-size: 0.66rem; font-weight: 800; letter-spacing: 0.08em; text-transform: uppercase; color: var(--emerald-bright); margin-bottom: 3px; }
.cond-grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(150px, 1fr)); gap: 8px; }
.cond-chip { background: var(--bg-elevated); border: 1px solid var(--border); border-radius: 10px; padding: 8px 10px; }
.cond-label { font-size: 0.66rem; text-transform: uppercase; letter-spacing: 0.06em; color: var(--muted); font-weight: 700; }
.cond-value { font-size: 0.8rem; color: var(--text); font-weight: 600; margin-top: 2px; }
.read-row {
  display: flex; align-items: flex-start; gap: 11px; padding: 11px 0;
  border-bottom: 1px solid var(--border);
}
.read-row:last-child { border-bottom: none; padding-bottom: 0; }
.read-idx {
  width: 24px; height: 24px; flex-shrink: 0; border-radius: 8px;
  background: var(--emerald-soft); border: 1px solid var(--emerald-border);
  color: var(--emerald-bright); font-size: 0.74rem; font-weight: 800;
  display: inline-flex; align-items: center; justify-content: center; margin-top: 2px;
}
.read-idx.miss { background: var(--amber-soft); border-color: var(--amber-border); color: #fbbf24; }
.read-head { display: flex; align-items: center; justify-content: space-between; gap: 8px; flex-wrap: wrap; }
.read-player { font-weight: 700; font-size: 0.92rem; }
.read-team { font-size: 0.76rem; color: var(--muted); margin-left: 6px; }
.read-angle { font-size: 0.72rem; font-weight: 800; color: var(--emerald-bright); background: var(--emerald-soft); border: 1px solid var(--emerald-border); padding: 2px 8px; border-radius: 999px; }
.read-rat { font-size: 0.82rem; color: var(--text-secondary); margin-top: 3px; }
.read-form {
  display: inline-flex; align-items: center; gap: 5px;
  margin-top: 6px; padding: 2px 9px; border-radius: 999px;
  font-size: 0.7rem; font-weight: 700; letter-spacing: 0.01em;
  color: #a7f3d0; background: rgba(16, 185, 129, 0.11); border: 1px solid rgba(52, 211, 153, 0.3);
}
@keyframes gsLivePulse { 0%, 100% { opacity: 1; transform: scale(1); } 50% { opacity: 0.4; transform: scale(0.8); } }
.live-badge { display: inline-flex; align-items: center; gap: 5px; padding: 2px 8px; border-radius: 999px; font-size: 0.66rem; font-weight: 800; letter-spacing: 0.05em; text-transform: uppercase; color: #fca5a5; background: rgba(239, 68, 68, 0.16); border: 1px solid rgba(239, 68, 68, 0.55); }
.live-dot { width: 6px; height: 6px; border-radius: 50%; background: #ef4444; box-shadow: 0 0 8px rgba(239, 68, 68, 0.85); animation: gsLivePulse 1.3s ease-in-out infinite; display: inline-block; }
.live-note-bar { display: flex; align-items: center; justify-content: space-between; gap: 8px; flex-wrap: wrap; margin-top: 8px; padding: 7px 10px; border-radius: 10px; font-size: 0.78rem; font-weight: 600; color: #f1f5f9; background: rgba(239, 68, 68, 0.08); border: 1px solid rgba(239, 68, 68, 0.28); border-left: 3px solid #ef4444; }
.live-updated-ts { font-size: 0.7rem; font-weight: 600; color: #94a3b8; white-space: nowrap; }
.read-live-stat { display: inline-flex; align-items: center; gap: 4px; margin-top: 6px; margin-left: 6px; padding: 2px 8px; border-radius: 999px; font-size: 0.7rem; font-weight: 800; color: #fde68a; background: rgba(245, 158, 11, 0.14); border: 1px solid rgba(251, 191, 36, 0.4); }
.read-idx.hit { color: #052e1e; background: #34d399; border-color: #34d399; }
.read-idx.live { color: #fca5a5; background: rgba(239, 68, 68, 0.16); border-color: rgba(239, 68, 68, 0.55); }
.related-list { display: flex; flex-direction: column; gap: 8px; }
.related-link {
  display: flex; align-items: center; justify-content: space-between; gap: 10px;
  padding: 10px 12px; border-radius: 10px; background: var(--bg-elevated); border: 1px solid var(--border);
  font-size: 0.84rem; transition: border-color .15s, background .15s;
}
.related-link:hover { border-color: var(--emerald-border); background: var(--card-hover); }
.archive-filters { display: flex; gap: 7px; overflow-x: auto; padding-bottom: 6px; margin-bottom: 14px; scrollbar-width: none; }
.archive-filters::-webkit-scrollbar { display: none; }
.ed-toggle-row {
  display: inline-flex;
  gap: 4px;
  padding: 3px;
  border-radius: 999px;
  background: rgba(15, 23, 42, 0.85);
  border: 1px solid var(--border);
  margin: 0 0 12px;
}
.ed-toggle-btn {
  appearance: none;
  border: 0;
  background: transparent;
  color: var(--muted);
  font-family: inherit;
  font-size: 0.78rem;
  font-weight: 700;
  padding: 6px 14px;
  border-radius: 999px;
  cursor: pointer;
  transition: background 0.15s ease, color 0.15s ease;
}
.ed-toggle-btn.active {
  background: rgba(52, 211, 153, 0.18);
  color: #a7f3d0;
}
.archive-row-static { cursor: default; }
.nav-pill-active {
  color: var(--emerald-bright);
  background: var(--emerald-soft);
  border-color: var(--emerald-border);
}
.badge-editor {
  display: inline-flex; align-items: center; gap: 4px;
  font-size: 0.72rem; font-weight: 800; letter-spacing: 0.03em; text-transform: uppercase;
  padding: 4px 10px; border-radius: 999px;
  color: #fde68a; background: rgba(245, 158, 11, 0.14); border: 1px solid rgba(245, 158, 11, 0.38);
}
.share-pill-btn {
  appearance: none; display: inline-flex; align-items: center; gap: 5px; cursor: pointer;
  margin-left: auto; padding: 5px 11px; border-radius: 999px;
  font-family: inherit; font-size: 0.72rem; font-weight: 700;
  color: var(--text-secondary); background: rgba(15, 23, 42, 0.8); border: 1px solid var(--border);
  transition: color 0.15s, border-color 0.15s, background 0.15s;
}
.share-pill-btn:hover { color: var(--emerald-bright); border-color: var(--emerald-border); background: var(--emerald-soft); }
.editor-pick-pill {
  display: inline-flex; align-items: center;
  font-size: 0.64rem; font-weight: 800; letter-spacing: 0.04em; text-transform: uppercase;
  padding: 2px 8px; border-radius: 999px; white-space: nowrap; flex-shrink: 0;
  color: #e2e8f0; background: rgba(148, 163, 184, 0.16); border: 1px solid rgba(148, 163, 184, 0.42);
}
.archive-card {
  background: var(--card); border: 1px solid var(--border); border-radius: var(--radius-sm);
  margin-bottom: 9px; overflow: hidden; transition: border-color .15s, background .15s;
}
.archive-card:hover { border-color: var(--border-strong); background: var(--card-hover); }
.archive-toggle {
  appearance: none; width: 100%; border: 0; background: transparent; color: inherit;
  font-family: inherit; text-align: left; cursor: pointer;
  display: flex; align-items: center; justify-content: space-between; gap: 10px;
  padding: 13px 15px;
}
.archive-main { min-width: 0; flex: 1; }
.archive-right { display: inline-flex; align-items: center; gap: 8px; flex-shrink: 0; }
.archive-chevron {
  display: inline-flex; align-items: center; justify-content: center;
  color: var(--muted); transition: transform .18s ease, color .18s ease;
}
.archive-card.open .archive-chevron { transform: rotate(180deg); color: var(--text); }
.archive-body {
  display: none; padding: 0 15px 14px; border-top: 1px solid rgba(255,255,255,0.06);
}
.archive-card.open .archive-body { display: block; }
.archive-note { font-size: 0.78rem; color: var(--muted); margin: 10px 0 8px; line-height: 1.45; }
.archive-leg {
  display: flex; align-items: flex-start; gap: 8px; padding: 7px 0;
  border-top: 1px solid rgba(255,255,255,0.05); font-size: 0.84rem; color: var(--text);
}
.archive-leg:first-of-type { border-top: 0; }
.archive-leg.missed { color: var(--muted); }
.leg-icon-hit { color: var(--emerald-bright); font-weight: 900; flex-shrink: 0; width: 16px; text-align: center; }
.leg-icon-miss { color: #f87171; font-weight: 900; flex-shrink: 0; width: 16px; text-align: center; }
.archive-full-link {
  display: inline-flex; align-items: center; gap: 5px; margin-top: 10px;
  font-size: 0.78rem; font-weight: 700; color: var(--emerald-bright); text-decoration: none;
}
.archive-full-link:hover { text-decoration: underline; }
.your-time-tag { font-size: 0.78rem; color: var(--text-secondary); margin-top: 2px; display: block; }
.countdown-pill {
  display: inline-flex; align-items: center; margin-left: 6px;
  font-size: 0.68rem; font-weight: 700; padding: 2px 8px; border-radius: 999px;
  color: #a7f3d0; background: rgba(16, 185, 129, 0.12); border: 1px solid rgba(52, 211, 153, 0.28);
  white-space: nowrap; vertical-align: middle;
}
.countdown-pill.started {
  color: #fde68a; background: rgba(245, 158, 11, 0.12); border-color: rgba(245, 158, 11, 0.3);
}
.filter-btn {
  flex-shrink: 0; display: inline-flex; align-items: center; gap: 5px;
  font-size: 0.76rem; font-weight: 700; color: var(--muted);
  background: var(--card); border: 1px solid var(--border); padding: 6px 12px; border-radius: 999px; cursor: pointer;
}
.filter-btn[data-filter="All"].active { color: #0B1220; background: #F8FAFC; border-color: #F8FAFC; }
.filter-btn[class*="sport-"] { color: var(--sport-accent); background: var(--sport-tint); border-color: var(--sport-border); }
.filter-btn[class*="sport-"].active { color: var(--sport-ink); background: var(--sport-accent); border-color: var(--sport-accent); }
.summary-pill {
  display: inline-block; font-size: 0.74rem; font-weight: 700; color: var(--emerald-bright);
  background: var(--emerald-soft); border: 1px solid var(--emerald-border);
  padding: 5px 12px; border-radius: 14px; margin-top: 8px;
  white-space: normal; max-width: 100%; line-height: 1.35; text-align: center;
}
.archive-row {
  display: flex; align-items: center; justify-content: space-between; gap: 12px;
  padding: 13px 15px; background: var(--card); border: 1px solid var(--border); border-radius: var(--radius-sm);
  margin-bottom: 9px; transition: border-color .15s, background .15s;
}
.archive-row:hover { border-color: var(--emerald-border); background: var(--card-hover); }
.archive-title { font-weight: 700; font-size: 0.92rem; display: flex; align-items: center; gap: 8px; flex-wrap: wrap; }
.archive-meta { font-size: 0.76rem; color: var(--muted); margin-top: 3px; }
.site-footer { border-top: 1px solid var(--border); background: rgba(9,13,22,0.72); padding: 24px 16px 34px; margin-top: 24px; }
.footer-inner { max-width: 820px; margin: 0 auto; display: flex; flex-direction: column; gap: 14px; }
.footer-support-copy { font-size: 0.8rem; color: var(--muted); text-align: center; margin-bottom: 8px; }
.footer-tip-buttons { display: flex; flex-wrap: wrap; justify-content: center; gap: 10px; }
.footer-tip-btn {
  display: inline-flex; align-items: center; gap: 7px; font-size: 0.8rem; font-weight: 700;
  padding: 9px 16px; border-radius: 10px; border: 1px solid var(--border-strong); background: rgba(255,255,255,0.05);
}
.footer-tip-coffee { border-color: rgba(245,158,11,0.4); color: #fde68a; background: rgba(245,158,11,0.1); }
.footer-tip-paypal { border-color: rgba(56,189,248,0.4); color: #bae6fd; background: rgba(56,189,248,0.1); }
.footer-top { display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 10px; font-size: 0.82rem; color: var(--muted); }
.footer-brand strong { color: var(--text-secondary); }
.compliance-box {
  background: rgba(17,24,39,0.72); border: 1px solid var(--border); border-radius: 12px;
  padding: 12px 14px; font-size: 0.76rem; color: var(--muted);
}
.compliance-box strong { display: block; color: var(--text-secondary); margin-bottom: 3px; }
"""


def sanitize_slug(raw: object) -> str:
    s = base_match_id(raw)
    s = re.sub(r"[^a-z0-9-]+", "-", s).strip("-")
    return s or "match"


def get_sport_family(sport_val: object) -> str:
    s = str(sport_val or "")
    if s in ("Cricket", "BBL", "WBBL", "Cricket-INTL", "Test", "ODI", "T20I"):
        return "cricket"
    if s in ("NRL", "NRLW"):
        return "nrl"
    if s == "AFL":
        return "afl"
    if s == "A-League":
        return "aleague"
    if s == "NBA":
        return "nba"
    if s == "NFL":
        return "nfl"
    return "cricket"


def get_sport_class(sport_val: object) -> str:
    return f"sport-{get_sport_family(sport_val)}"


def get_sport_icon_svg(sport_val: object, size: int = 12) -> str:
    fam = get_sport_family(sport_val)
    inner = {
        "cricket": '<circle cx="12" cy="12" r="9"></circle><path d="M7.2 7.2c2.2 2.4 3.4 4.1 5.6 6.5"></path><path d="M11.2 11.2c2.2 2.4 3.4 4.1 5.6 6.5" stroke-dasharray="1.8 2"></path><path d="M6.8 9.2l2.1-2.1"></path><path d="M15.1 17.1l2.1-2.1"></path>',
        "nrl": '<ellipse cx="12" cy="12" rx="10" ry="6.2" transform="rotate(-18 12 12)"></ellipse><path d="M4.2 14.6c4.2-2.6 11.4-4.9 15.6-5.2"></path>',
        "afl": '<ellipse cx="12" cy="12" rx="6.5" ry="10" transform="rotate(20 12 12)"></ellipse><line x1="12" y1="2.4" x2="12" y2="21.6" transform="rotate(20 12 12)"></line>',
        "aleague": '<circle cx="12" cy="12" r="9.2"></circle><polygon points="12,7.8 15.8,10.5 14.3,14.8 9.7,14.8 8.2,10.5"></polygon><line x1="12" y1="2.8" x2="12" y2="7.8"></line><line x1="20.6" y1="9" x2="15.8" y2="10.5"></line><line x1="17.2" y1="19.5" x2="14.3" y2="14.8"></line><line x1="6.8" y1="19.5" x2="9.7" y2="14.8"></line><line x1="3.4" y1="9" x2="8.2" y2="10.5"></line>',
        "nba": '<circle cx="12" cy="12" r="9.2"></circle><line x1="2.8" y1="12" x2="21.2" y2="12"></line><line x1="12" y1="2.8" x2="12" y2="21.2"></line><path d="M5.6 5.6c2.6 2.6 2.6 10.2 0 12.8"></path><path d="M18.4 5.6c-2.6 2.6-2.6 10.2 0 12.8"></path>',
        "nfl": '<ellipse cx="12" cy="12" rx="10" ry="6" transform="rotate(-35 12 12)"></ellipse><g transform="rotate(-35 12 12)"><line x1="8" y1="12" x2="16" y2="12"></line><line x1="9.5" y1="10" x2="9.5" y2="14"></line><line x1="12" y1="9.7" x2="12" y2="14.3"></line><line x1="14.5" y1="10" x2="14.5" y2="14"></line></g>',
    }.get(fam, "")
    return f'<span class="sport-icon" aria-hidden="true"><svg width="{size}" height="{size}" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round">{inner}</svg></span>'


def infer_read_type(sport_val: object, count: int, item_or_type: object = None) -> str:
    n = int(count or 0)
    if isinstance(item_or_type, str) and item_or_type.strip():
        return item_or_type.strip().lower()
    item = item_or_type if isinstance(item_or_type, dict) else None
    if item:
        rt = str(item.get("readType") or "").strip().lower()
        if rt:
            return rt
        parts = [
            str(item.get("id") or ""),
            str(item.get("slug") or ""),
            str(item.get("match") or ""),
            str(item.get("note") or ""),
        ]
        for leg in (item.get("legs") or []):
            if isinstance(leg, dict):
                parts.append(str(leg.get("text") or ""))
        blob = " ".join(parts).lower()
    else:
        blob = ""
    if n == 1:
        if "exact score" in blob or "pick the score" in blob or "-pts-" in blob:
            return "exact-score"
        return "single"
    if str(sport_val or "") in ("Cricket-INTL", "Test", "ODI", "T20I"):
        if "1st inn" in blob or "first inn" in blob:
            return "first-innings"
        return "standalone"
    return "same-game"


def format_read_label(sport_val: object, count: int, item_or_type: object = None) -> str:
    n = int(count or 0)
    rt = infer_read_type(sport_val, n, item_or_type)
    if rt == "exact-score":
        return "Exact Score Read"
    if rt == "single":
        return "Single Stat Read"
    if rt == "first-innings":
        return "1st Innings Read" if n == 1 else f"{n}-Leg 1st Innings Read"
    if rt == "standalone":
        return "Standalone Read" if n == 1 else f"{n} Standalone Reads"
    return "Single Stat Read" if n == 1 else f"{n}-Leg Same-Game Read"


def format_us_tipoff(iso_str: object) -> str:
    """Return a compact US Eastern time string alongside AEDT for NBA/NFL SEO clarity."""
    if not iso_str:
        return ""
    try:
        from zoneinfo import ZoneInfo
        d = parse_iso_timestamp(str(iso_str)).astimezone(ZoneInfo("America/New_York"))
        return d.strftime("%a %d %b, %I:%M %p %Z").replace(" 0", " ").replace("AM", "am").replace("PM", "pm")
    except Exception:
        return ""

def _match_non_us_venue_tz(text: str) -> str:
    if re.search(r"go media|mount smart|mt smart|auckland|sky stadium|wellington|christchurch|eden park|auckland fc|wellington phoenix", text):
        return "Pacific/Auckland"
    if re.search(r"brisbane|gold coast|redcliffe|gabba|suncorp|kayo|heritage|metricon|people first|cbus", text):
        return "Australia/Brisbane"
    if re.search(r"adelaide", text):
        return "Australia/Adelaide"
    if re.search(r"perth|optus|hbf", text):
        return "Australia/Perth"
    if re.search(r"melbourne|mcg|marvel|docklands|aami park|junction oval|geelong|gmhba|sydney|scg|accor|allianz|commbank|engie|showground|manuka|canberra|hobart|ninja|bellerive|launceston|utas|newcastle|wollongong|gosford|polytec", text):
        return "Australia/Sydney"
    return ""


def _match_us_venue_tz(text: str) -> str:
    if re.search(r"phoenix|arizona|phx arena|footprint|suns|cardinals", text):
        return "America/Phoenix"
    if re.search(r"los angeles|san francisco|sacramento|portland|seattle|las vegas|golden state|crypto\.com|chase center|intuit|sofi|lumen|levi's|allegiant|clippers|lakers|warriors|kings|blazers|rams|chargers|49ers|seahawks|raiders", text):
        return "America/Los_Angeles"
    if re.search(r"denver|utah|salt lake|delta center|ball arena|empower field|nuggets|jazz|broncos", text):
        return "America/Denver"
    if re.search(r"chicago|dallas|houston|memphis|minnesota|new orleans|oklahoma|san antonio|milwaukee|american airlines|target center|fedexforum|toyota center|united center|fiserv|frost bank|smoothie king|paycom|at&t stadium|lambeau|soldier field|arrowhead|nrg stadium|us bank|caesars superdome", text):
        return "America/Chicago"
    if re.search(r"new york|brooklyn|boston|philadelphia|toronto|miami|orlando|atlanta|charlotte|cleveland|detroit|indiana|washington|barclays|madison square|td garden|wells fargo|scotiabank|kaseya|kia center|state farm|spectrum|rocket mortgage|little caesars|gainbridge|capital one|metlife|gillette|lincoln financial|hard rock|mercedes-benz|bank of america", text):
        return "America/New_York"
    return ""


def infer_venue_tz(match: dict) -> str:
    """Infer official local IANA timezone for a match venue (venue & home team checked first)."""
    explicit = str(match.get("venueTimeZone") or "").strip()
    if explicit:
        return explicit
    sport = str(match.get("sport") or "")
    venue = str(match.get("venue") or "").lower()
    team_a = str(match.get("teamA") or "").lower()
    team_b = str(match.get("teamB") or "").lower()
    if sport in ("NBA", "NFL"):
        return _match_us_venue_tz(venue) or _match_us_venue_tz(team_b) or _match_us_venue_tz(team_a) or "America/New_York"
    return _match_non_us_venue_tz(venue) or _match_non_us_venue_tz(team_a) or _match_non_us_venue_tz(team_b) or "Australia/Sydney"


def format_venue_local_time(match: dict) -> str:
    """Format a match's startIso in its official venue local timezone."""
    iso_str = match.get("startIso")
    if not iso_str:
        return "TBC"
    try:
        from zoneinfo import ZoneInfo
        d = parse_iso_timestamp(str(iso_str)).astimezone(ZoneInfo(infer_venue_tz(match)))
        return d.strftime("%a %d %b %Y, %I:%M %p %Z").replace(" 0", " ").replace("AM", "am").replace("PM", "pm")
    except Exception:
        return format_syd_date(iso_str)


def dated_match_slug(item: dict) -> str:
    raw = str(item.get("slug") or item.get("id") or "match").strip().lower()
    raw = re.sub(r"[^a-z0-9-]+", "-", raw).strip("-") or "match"
    if DATE_SUFFIX_RE.search(raw):
        return raw
    for key in ("startIso", "dateIso"):
        iso = item.get(key)
        if iso:
            try:
                ymd = parse_iso_timestamp(str(iso)).astimezone(SYDNEY_TZ).strftime("%Y-%m-%d")
                return f"{raw}-{ymd}"
            except Exception:
                pass
    lbl = item.get("dateLabel")
    if lbl:
        m = re.search(r"(\d{4}-\d{2}-\d{2})", str(lbl))
        if m:
            return f"{raw}-{m.group(1)}"
    return raw


def editor_pick_slug(item: dict) -> str:
    base = re.sub(r"^ed-", "", dated_match_slug(item))
    return base if base.startswith("editor-") else f"editor-{base}"


def esc(val: object) -> str:
    return html_lib.escape(str(val if val is not None else ""), quote=True)


def extract_teams(match_label: str) -> list[str]:
    parts = re.split(r"\s+(?:vs\.?|v\.?|@)\s+", str(match_label or ""), flags=re.I)
    return [p.strip().lower() for p in parts if len(p.strip()) >= 3]


def format_syd_date(iso_str: object) -> str:
    if not iso_str:
        return "TBC"
    try:
        d = parse_iso_timestamp(str(iso_str)).astimezone(SYDNEY_TZ)
        return d.strftime("%a %d %b %Y, %I:%M %p %Z").replace(" 0", " ").replace("AM", "am").replace("PM", "pm")
    except Exception:
        return str(iso_str)


def format_archive_date(iso_str: object) -> str:
    """Format ISO timestamp as date only (no clock time or timezone) for /archive/ cards."""
    if not iso_str:
        return "TBC"
    try:
        d = parse_iso_timestamp(str(iso_str)).astimezone(SYDNEY_TZ)
        return d.strftime("%a %d %b %Y").replace(" 0", " ")
    except Exception:
        return str(iso_str)


def extract_round_label(item: dict) -> str:
    """Extract a clean round/stage label (e.g. 'Round 10') if present on the entry."""
    explicit = str(item.get("round") or "").strip()
    if explicit:
        return explicit
    for field in ("leagueLabel", "note"):
        val = str(item.get(field) or "")
        m = re.search(r"\b(Round\s+\d+|Grand Final|Preliminary Final|Semi[- ]?Final|Elimination Final)\b", val, re.I)
        if m:
            lbl = m.group(1)
            return lbl if lbl.lower().startswith("round") else lbl
    return ""


def iso_date_only(iso_str: object, fallback: str) -> str:
    if not iso_str:
        return fallback
    try:
        return parse_iso_timestamp(str(iso_str)).astimezone(SYDNEY_TZ).strftime("%Y-%m-%d")
    except Exception:
        return fallback


def render_static_shell(title: str, description: str, canonical_url: str, body_html: str, extra_script: str = "", active_nav: str = "") -> str:
    archive_cls = "nav-pill nav-pill-active" if active_nav == "archive" else "nav-pill"
    archive_aria = ' aria-current="page"' if active_nav == "archive" else ""
    return f"""<!DOCTYPE html>
<html lang="en-AU">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0, viewport-fit=cover" />
  <title>{esc(title)}</title>
  <meta name="description" content="{esc(description)}" />
  <link rel="canonical" href="{esc(canonical_url)}" />
  <meta property="og:title" content="{esc(title)}" />
  <meta property="og:description" content="{esc(description)}" />
  <meta property="og:url" content="{esc(canonical_url)}" />
  <meta property="og:type" content="article" />
  <meta name="theme-color" content="#090d16" />
  <style>{STATIC_CSS}</style>
</head>
<body>
  <header class="topbar">
    <div class="topbar-inner">
      <a href="{SITE_URL}/" class="brand" aria-label="GameScript home">
        <span class="brand-mark" aria-hidden="true">
          <svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="#062118" stroke-width="2.8" stroke-linecap="round" stroke-linejoin="round">
            <polyline points="4 17 10 11 14 15 20 7"></polyline>
            <circle cx="20" cy="7" r="1.6" fill="#062118"></circle>
          </svg>
        </span>
        <span class="brand-text">Game<span>Script</span></span>
      </a>
      <nav class="nav-right" aria-label="Site navigation">
        <a href="{SITE_URL}/archive/" class="{archive_cls}"{archive_aria}>Archive</a>
        <span class="age-pill">18+</span>
        <a href="#support" class="nav-pill">Support</a>
      </nav>
    </div>
  </header>
  <main class="main">
{body_html}
  </main>
  <footer class="site-footer" id="support">
    <div class="footer-inner">
      <div>
        <p class="footer-support-copy">If you found this useful, feel free to support the project:</p>
        <div class="footer-tip-buttons">
          <a href="{BUY_COFFEE_URL}" target="_blank" rel="noopener noreferrer" class="footer-tip-btn footer-tip-coffee">Buy Us a Coffee</a>
          <a href="{PAYPAL_URL}" target="_blank" rel="noopener noreferrer" class="footer-tip-btn footer-tip-paypal">Tip via PayPal</a>
        </div>
      </div>
      <div class="footer-top">
        <span class="footer-brand"><strong>GameScript</strong> &middot; gamescript.com.au</span>
        <a href="mailto:{CONTACT_EMAIL}" class="nav-pill">Contact</a>
      </div>
      <div class="compliance-box">
        <strong>18+ &middot; GameScript &mdash; Sports Analysis Only</strong>
        Independent sports previews, match context, and player-stat reads for informational and entertainment purposes only. No subscriptions or paywalls.
      </div>
    </div>
  </footer>
{extra_script}
</body>
</html>
"""


STATIC_SHARE_JS = """  <script>
    (function () {
      document.addEventListener("click", function (e) {
        var btn = e.target.closest("[data-share-btn]");
        if (!btn) return;
        var title = btn.getAttribute("data-share-title") || document.title;
        var text = btn.getAttribute("data-share-text") || title;
        var url = btn.getAttribute("data-share-url") || window.location.href;
        var lbl = btn.querySelector(".share-label");
        function fallbackCopy() {
          function done() {
            if (!lbl) return;
            var prev = lbl.textContent;
            lbl.textContent = "Link copied!";
            setTimeout(function () { lbl.textContent = prev; }, 2200);
          }
          if (navigator.clipboard && navigator.clipboard.writeText) {
            navigator.clipboard.writeText(url).then(done).catch(done);
          } else {
            var ta = document.createElement("textarea");
            ta.value = url;
            ta.style.position = "fixed";
            ta.style.opacity = "0";
            document.body.appendChild(ta);
            ta.select();
            try { document.execCommand("copy"); } catch (_) {}
            document.body.removeChild(ta);
            done();
          }
        }
        if (navigator.share) {
          navigator.share({ title: title, text: text, url: url }).catch(function (err) {
            if (!err || err.name !== "AbortError") fallbackCopy();
          });
        } else {
          fallbackCopy();
        }
      });
    })();
  </script>"""


def render_share_btn(title: str, text: str, url: str) -> str:
    return (
        f'<button type="button" class="share-pill-btn" data-share-btn '
        f'data-share-title="{esc(title)}" data-share-text="{esc(text)}" data-share-url="{esc(url)}">'
        f'<svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" '
        f'stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">'
        f'<circle cx="18" cy="5" r="3"></circle><circle cx="6" cy="12" r="3"></circle><circle cx="18" cy="19" r="3"></circle>'
        f'<line x1="8.59" y1="13.51" x2="15.42" y2="17.49"></line><line x1="15.41" y1="6.51" x2="8.59" y2="10.49"></line>'
        f'</svg><span class="share-label">Share</span></button>'
    )


def render_related_html(teams: list[str], current_slug: str, all_results: list[dict]) -> str:
    if not teams:
        return ""
    related = []
    for r in all_results:
        r_slug = dated_match_slug(r)
        if r_slug == current_slug:
            continue
        r_match_low = str(r.get("match") or "").lower()
        if any(t in r_match_low for t in teams):
            related.append(r)
        if len(related) >= 6:
            break
    if not related:
        return ""
    items = []
    for r in related:
        r_slug = dated_match_slug(r)
        hits, leg_count, void_count = compute_result_tally(r)
        outcome = str(r.get("outcome") or "")
        badge_cls = "badge-void" if (outcome in ("Pending", "Void") or void_count > 0) else ("badge-hit" if outcome == "Hit" else "badge-miss")
        badge_txt = format_result_badge_text(outcome, void_count)
        badge_label = badge_txt if outcome == "Pending" else f"{badge_txt} ({hits}/{leg_count})"
        date_part = format_archive_date(r.get("startIso"))
        round_part = extract_round_label(r)
        meta_part = f"{esc(date_part)} &middot; {esc(round_part)}" if round_part else esc(date_part)
        items.append(
            f'<a class="related-link" href="{SITE_URL}/matches/{esc(r_slug)}/">'
            f'<span><span class="league-pill sport-pill {get_sport_class(r.get("league"))}" style="margin-right:7px">{get_sport_icon_svg(r.get("league"), 11)}{esc(r.get("league"))}</span>'
            f'<strong>{esc(r.get("match"))}</strong> '
            f'<span class="meta">&middot; {meta_part}</span></span>'
            f'<span class="{badge_cls}">{esc(badge_label)}</span>'
            f'</a>'
        )
    return f"""    <section class="panel" aria-label="Related past reads">
      <h2>Related Past Reads <span class="panel-badge">{len(related)}</span></h2>
      <div class="related-list">{"".join(items)}</div>
    </section>"""


def _form_pill(rd: dict) -> str:
    val = str(rd.get("form") or "").strip()
    return f'<div class="read-form">{esc(val)}</div>' if val else ""


def _is_item_live(item: dict, legs: list[dict] | None = None) -> bool:
    if item.get("liveUpdates") is True:
        return True
    if str(item.get("liveNote") or "").strip():
        return True
    for l in (legs or []):
        if isinstance(l, dict):
            st = str(l.get("liveState") or "pending").strip().lower()
            if str(l.get("liveStat") or "").strip() or (st and st != "pending"):
                return True
    return False


def _format_live_updated_aedt(iso: object) -> str:
    raw = str(iso or "").strip()
    if not raw:
        return ""
    try:
        dt_obj = parse_iso_timestamp(raw).astimezone(SYDNEY_TZ)
        hour_12 = dt_obj.hour % 12 or 12
        ampm = "am" if dt_obj.hour < 12 else "pm"
        tz_lbl = dt_obj.tzname() or "AEDT"
        return f"Updated {hour_12}:{dt_obj.minute:02d} {ampm} {tz_lbl}"
    except Exception:
        return ""


def _render_live_badge() -> str:
    return '<span class="live-badge"><span class="live-dot" aria-hidden="true"></span>LIVE UPDATES</span>'


def _render_live_note_bar(item: dict, legs: list[dict] | None = None) -> str:
    if not _is_item_live(item, legs):
        return ""
    note = str(item.get("liveNote") or "").strip()
    ts = _format_live_updated_aedt(item.get("liveUpdatedAt"))
    if not note and not ts:
        return ""
    note_html = f"<span>{esc(note)}</span>" if note else "<span>Live tracking active</span>"
    ts_html = f'<span class="live-updated-ts">{esc(ts)}</span>' if ts else ""
    return f'<div class="live-note-bar">{note_html}{ts_html}</div>'


def _render_live_stat_pill(leg: dict) -> str:
    val = str(leg.get("liveStat") or "").strip()
    return f'<span class="read-live-stat">{esc(val)}</span>' if val else ""



STATIC_LIVE_HYDRATE_JS = r"""  <script>
    (function () {
      var hero = document.querySelector("[data-live-kind][data-live-slug]");
      if (!hero) return;
      var kind = hero.getAttribute("data-live-kind") || "";
      var targetSlug = hero.getAttribute("data-live-slug") || "";
      if (!kind || !targetSlug) return;

      function escHtml(v) {
        return String(v == null ? "" : v)
          .replace(/&/g, "&amp;")
          .replace(/</g, "&lt;")
          .replace(/>/g, "&gt;")
          .replace(/"/g, "&quot;")
          .replace(/'/g, "&#39;");
      }

      function epSlug(ep) {
        var raw = String((ep && (ep.slug || ep.id)) || "").trim().toLowerCase();
        if (!raw) return "";
        if (raw.indexOf("editor-") === 0) return raw;
        if (raw.indexOf("ed-") === 0) return "editor-" + raw.slice(3);
        return "editor-" + raw;
      }

      function matchSlugWithDate(m) {
        var s = String((m && m.slug) || "").trim();
        var iso = String((m && m.startIso) || "");
        var d = iso.slice(0, 10);
        if (d && s && s.indexOf(d) === -1) return s + "-" + d;
        return s;
      }

      function fmtAedt(iso) {
        if (!iso) return "";
        var dt = new Date(iso);
        if (isNaN(dt.getTime())) return "";
        try {
          var base = new Intl.DateTimeFormat("en-AU", {
            hour: "numeric",
            minute: "2-digit",
            hour12: true,
            timeZone: "Australia/Sydney"
          }).format(dt).replace(/\s+(am|pm)\b/i, function (_, ap) { return " " + ap.toLowerCase(); });
          var tz = new Intl.DateTimeFormat("en-AU", {
            timeZoneName: "short",
            timeZone: "Australia/Sydney"
          }).formatToParts(dt).find(function (p) { return p.type === "timeZoneName"; });
          return "Updated " + base + " " + (tz ? tz.value : "AEDT");
        } catch (e) {
          return "";
        }
      }

      function isLive(item, legs) {
        if (!item) return false;
        if (item.liveUpdates === true) return true;
        if (String(item.liveNote || "").trim()) return true;
        return (legs || []).some(function (l) {
          var st = String((l && l.liveState) || "pending").toLowerCase();
          return Boolean(l && String(l.liveStat || "").trim()) || (st && st !== "pending");
        });
      }

      function activeReads(m) {
        var stages = (m && m.stages) || {};
        var def = String((m && m.defaultStage) || "").toLowerCase();
        if (def && stages[def] && Array.isArray(stages[def].reads)) return stages[def].reads;
        if (stages.confirmed && Array.isArray(stages.confirmed.reads)) return stages.confirmed.reads;
        if (stages.early && Array.isArray(stages.early.reads)) return stages.early.reads;
        return [];
      }

      function applyLive(item, legs, isEditor) {
        var live = isLive(item, legs);
        var badgeSlot = hero.querySelector("[data-live-badge-slot]");
        if (badgeSlot) {
          badgeSlot.innerHTML = live
            ? '<span class="live-badge"><span class="live-dot" aria-hidden="true"></span>LIVE UPDATES</span>'
            : "";
        }
        var noteSlot = hero.querySelector("[data-live-note-slot]");
        if (noteSlot) {
          var note = String((item && item.liveNote) || "").trim();
          var ts = fmtAedt(item && item.liveUpdatedAt);
          if (live && (note || ts)) {
            noteSlot.innerHTML = '<div class="live-note-bar"><span>' +
              escHtml(note || "Live tracking active") + '</span>' +
              (ts ? '<span class="live-updated-ts">' + escHtml(ts) + '</span>' : '') + '</div>';
          } else {
            noteSlot.innerHTML = "";
          }
        }
        document.querySelectorAll("[data-live-leg-idx]").forEach(function (row) {
          var idx = Number(row.getAttribute("data-live-leg-idx"));
          var leg = legs[idx];
          if (!leg) return;
          var st = String(leg.liveState || "").trim().toLowerCase();
          var iconEl = row.querySelector("[data-live-icon]");
          if (iconEl) {
            if (st === "hit") {
              iconEl.className = "read-idx hit";
              iconEl.setAttribute("aria-label", "Hit");
              iconEl.innerHTML = "&#10003;";
            } else if (st === "miss") {
              iconEl.className = "read-idx miss";
              iconEl.setAttribute("aria-label", "Miss");
              iconEl.innerHTML = "&#10005;";
            } else if (st === "void") {
              iconEl.className = "read-idx void";
              iconEl.setAttribute("aria-label", "Void");
              iconEl.innerHTML = "&#8856;";
            } else if (st === "live") {
              iconEl.className = "read-idx live";
              iconEl.setAttribute("aria-label", "Live");
              iconEl.innerHTML = '<span class="live-dot" aria-hidden="true"></span>';
            } else if (live) {
              iconEl.className = isEditor ? "read-idx void" : "read-idx";
              iconEl.setAttribute("aria-label", "Pending");
              iconEl.innerHTML = "&#9675;";
            }
          }
          var labelEl = row.querySelector("[data-live-state-label]");
          if (labelEl && isEditor) {
            var lbl = st === "live" ? "Live" : (st === "hit" ? "Hit" : (st === "miss" ? "Miss" : (st === "void" ? "Void" : "Pending")));
            var col = (st === "live" || st === "hit") ? "#6EE7B7" : (st === "miss" ? "#FECACA" : "#FCD34D");
            labelEl.textContent = lbl;
            labelEl.style.color = col;
          }
          var statSlot = row.querySelector("[data-live-stat-slot]");
          if (statSlot) {
            var stat = String(leg.liveStat || "").trim();
            statSlot.innerHTML = stat ? '<span class="read-live-stat">' + escHtml(stat) + '</span>' : "";
          }
        });
      }

      fetch("/matches.json?t=" + Date.now(), { cache: "no-store" })
        .then(function (r) { return r.ok ? r.json() : null; })
        .then(function (data) {
          if (!data) return;
          if (kind === "editor") {
            var eps = Array.isArray(data.editorPicks) ? data.editorPicks : [];
            var ep = eps.find(function (x) {
              return epSlug(x) === targetSlug || String(x.slug || "") === targetSlug || String(x.id || "") === targetSlug;
            });
            if (ep) applyLive(ep, Array.isArray(ep.legs) ? ep.legs : [], true);
          } else if (kind === "match") {
            var ms = Array.isArray(data.matches) ? data.matches : [];
            var m = ms.find(function (x) {
              return matchSlugWithDate(x) === targetSlug || String(x.slug || "") === targetSlug;
            });
            if (m) applyLive(m, activeReads(m), false);
          }
        })
        .catch(function () {});
    })();
  </script>"""


def _live_leg_idx_html(leg: dict, fallback_idx: int, is_live: bool = False) -> str:
    st = str(leg.get("liveState") or "").strip().lower()
    if st == "hit":
        return '<span class="read-idx hit" data-live-icon="1" aria-label="Hit">&#10003;</span>'
    if st == "miss":
        return '<span class="read-idx miss" data-live-icon="1" aria-label="Miss">&#10005;</span>'
    if st == "void":
        return '<span class="read-idx void" data-live-icon="1" aria-label="Void">&#8856;</span>'
    if st == "live":
        return '<span class="read-idx live" data-live-icon="1" aria-label="Live"><span class="live-dot" aria-hidden="true"></span></span>'
    if is_live:
        return '<span class="read-idx" data-live-icon="1" aria-label="Pending">&#9675;</span>'
    return f'<span class="read-idx" data-live-icon="1">{fallback_idx}</span>'


def render_stage_panel(stage: dict, title: str, badge: str, status_banner_html: str = "") -> str:
    conds_html = "".join(
        f'<div class="cond-chip"><div class="cond-label">{esc(c.get("label"))}</div>'
        f'<div class="cond-value">{esc(c.get("value"))}</div></div>'
        for c in (stage.get("conditions") or [])
    )
    stage_reads = stage.get("reads") or []
    any_leg_live = _is_item_live({}, stage_reads)
    reads_html = "".join(
        f'<div class="read-row" data-live-leg-idx="{i}">'
        f'{_live_leg_idx_html(rd, i + 1, any_leg_live)}'
        f'<div style="flex:1">'
        f'<div class="read-head"><div><span class="read-player">{esc(rd.get("player"))}</span>'
        f'<span class="read-team">{esc(rd.get("team"))}</span></div>'
        f'<span class="read-angle">{esc(rd.get("angle"))}</span></div>'
        f'<div class="read-rat">{esc(rd.get("rationale"))}</div>'
        f'<div style="display:flex;flex-wrap:wrap;align-items:center;">{_form_pill(rd)}<span data-live-stat-slot="1">{_render_live_stat_pill(rd)}</span></div>'
        f'</div></div>'
        for i, rd in enumerate(stage_reads)
    )
    return f"""    <section class="panel">
      <h2>{esc(title)} <span class="panel-badge">{esc(badge)}</span></h2>
      <p class="meta" style="margin-bottom:10px">{esc(stage.get("updated"))}</p>
      <p class="script-text">{esc(stage.get("script"))}</p>
      <div class="cond-grid" style="margin-bottom:12px">{conds_html}</div>
      {status_banner_html}
      <div>{reads_html}</div>
    </section>"""


def generate_static_pages(data: dict, out_dir: Path = Path(".")) -> dict[str, int]:
    """Generate matches/<slug>/index.html, archive/index.html, sitemap.xml, and robots.txt."""
    matches = data.get("matches") or []
    results = data.get("results") or []
    editor_picks = data.get("editorPicks") or []
    today_str = dt.datetime.now(SYDNEY_TZ).strftime("%Y-%m-%d")

    matches_dir = out_dir / "matches"
    archive_dir = out_dir / "archive"
    matches_dir.mkdir(parents=True, exist_ok=True)
    archive_dir.mkdir(parents=True, exist_ok=True)

    sitemap_entries: list[tuple[str, str]] = [
        (f"{SITE_URL}/", today_str),
        (f"{SITE_URL}/archive/", today_str),
    ]
    seen_slugs: set[str] = set()
    match_pages_written = 0

    PREVIEW_TIME_JS = """  <script>
    (function () {
      function updateTimes() {
        var now = Date.now();
        document.querySelectorAll("[data-countdown-iso]").forEach(function (el) {
          var iso = el.getAttribute("data-countdown-iso");
          if (!iso) return;
          var t = new Date(iso).getTime();
          if (isNaN(t)) return;
          var diff = t - now;
          if (diff <= 0) {
            el.textContent = "Started";
            el.classList.add("started");
            return;
          }
          var mins = Math.max(1, Math.ceil(diff / 60000));
          var d = Math.floor(mins / 1440);
          var h = Math.floor((mins % 1440) / 60);
          var m = mins % 60;
          el.textContent = d > 0 ? ("Starts in " + d + "d " + h + "h") : (h > 0 ? ("Starts in " + h + "h " + m + "m") : ("Starts in " + m + "m"));
          el.classList.remove("started");
        });
        document.querySelectorAll("[data-your-time-iso]").forEach(function (el) {
          var iso = el.getAttribute("data-your-time-iso");
          var vt = el.getAttribute("data-venue-time") || "";
          if (!iso) return;
          try {
            var d = new Date(iso);
            if (isNaN(d.getTime())) return;
            var tzMap = {
              "America/New_York": [[-300, "EST"], [-240, "EDT"]],
              "America/Chicago": [[-360, "CST"], [-300, "CDT"]],
              "America/Denver": [[-420, "MST"], [-360, "MDT"]],
              "America/Phoenix": [[-420, "MST"]],
              "America/Los_Angeles": [[-480, "PST"], [-420, "PDT"]],
              "Australia/Sydney": [[600, "AEST"], [660, "AEDT"]],
              "Australia/Melbourne": [[600, "AEST"], [660, "AEDT"]],
              "Australia/Hobart": [[600, "AEST"], [660, "AEDT"]],
              "Australia/Brisbane": [[600, "AEST"]],
              "Australia/Adelaide": [[570, "ACST"], [630, "ACDT"]],
              "Australia/Perth": [[480, "AWST"]],
              "Pacific/Auckland": [[720, "NZST"], [780, "NZDT"]]
            };
            function tzOffsetMin(dt, tz) {
              if (!tz) return -dt.getTimezoneOffset();
              var ps = new Intl.DateTimeFormat("en-US", {
                timeZone: tz, hour12: false,
                year: "numeric", month: "2-digit", day: "2-digit",
                hour: "2-digit", minute: "2-digit", second: "2-digit"
              }).formatToParts(dt);
              var gv = function (t) { return Number((ps.find(function (x) { return x.type === t; }) || {}).value || 0); };
              var asUtc = Date.UTC(gv("year"), gv("month") - 1, gv("day"), gv("hour") % 24, gv("minute"), gv("second"));
              return Math.round((asUtc - dt.getTime()) / 60000);
            }
            function friendlyAbbr(dt, tz) {
              var resolved = tz || (Intl.DateTimeFormat().resolvedOptions().timeZone || "");
              var entries = tzMap[resolved];
              if (entries) {
                var off = tzOffsetMin(dt, resolved);
                for (var i = 0; i < entries.length; i++) {
                  if (entries[i][0] === off) return entries[i][1];
                }
              }
              var opts = { timeZoneName: "short" };
              if (resolved) opts.timeZone = resolved;
              var rp = new Intl.DateTimeFormat("en-US", opts).formatToParts(dt);
              return (rp.find(function (x) { return x.type === "timeZoneName"; }) || {}).value || "";
            }
            var vtz = el.getAttribute("data-venue-tz") || "";
            var viewerTz = Intl.DateTimeFormat().resolvedOptions().timeZone || "";
            if (vtz && tzOffsetMin(d, vtz) === tzOffsetMin(d, viewerTz)) {
              el.textContent = "";
              return;
            }
            var localBase = new Intl.DateTimeFormat("en-AU", {
              weekday: "short", day: "numeric", month: "short", year: "numeric",
              hour: "numeric", minute: "2-digit", hour12: true
            }).format(d).replace(/,\\s+/g, " ").replace(/\\s+(am|pm)\\b/i, function (_, ap) { return " " + ap.toLowerCase(); });
            var localAbbr = friendlyAbbr(d, viewerTz);
            var local = localAbbr ? (localBase + " " + localAbbr) : localBase;
            el.textContent = "Your time: " + local;
          } catch (e) {}
        });
      }
      updateTimes();
      setInterval(updateTimes, 60000);
    })();
  </script>"""

    # 1. Active matches
    for m in matches:
        slug = dated_match_slug(m)
        if slug in seen_slugs:
            continue
        seen_slugs.add(slug)
        matchup = f"{m.get('teamA', '')} vs {m.get('teamB', '')}".strip()
        sport = str(m.get("sport") or "")
        canonical = f"{SITE_URL}/matches/{slug}/"
        if sport in ("NBA", "NFL"):
            title = f"{matchup} Preview, Player Props & Analysis | GameScript"
            desc = f"{sport} game preview, matchup breakdown and player props for {matchup} at {m.get('venue') or ''}. {m.get('anglePreview') or ''}".strip()[:158]
        else:
            title = f"{matchup} Preview & Stats | GameScript"
            desc = f"{m.get('leagueLabel') or sport} preview and player-stat reads for {matchup} at {m.get('venue') or ''}. {m.get('anglePreview') or ''}".strip()[:158]

        stages = m.get("stages") or {}
        is_conf = is_match_confirmed(m)
        is_cricket = get_sport_family(sport) == "cricket"
        conf_stage = stages.get("confirmed")
        early_stage = stages.get("early")
        active_stage = conf_stage if (is_conf and isinstance(conf_stage, dict) and conf_stage.get("reads")) else (early_stage or conf_stage or {})
        now_syd_static = dt.datetime.now(SYDNEY_TZ)
        clock_state = get_match_clock_state(m, now_syd_static)

        raw_change = m.get("whatChanged") or active_stage.get("whatChanged") or active_stage.get("diffNote") or ""
        cleaned_change = re.sub(r"^(Post-Toss Update|What changed)\s*:\s*", "", str(raw_change), flags=re.I).strip()
        is_no_change = bool(re.match(r"^(no (?:late )?(?:xi |lineup |toss )?changes|unchanged)", cleaned_change, flags=re.I))

        pill_extra_cls = ""
        if clock_state == "awaiting":
            # Priority 1b — Beyond typical per-sport duration (ALL sports)
            pill_label = "Awaiting Result"
            pill_extra_cls = " badge-awaiting"
            status_banner = '<p class="meta" style="margin-bottom:10px">Match likely finished &middot; Waiting on final stats to log the result.</p>'
        elif clock_state == "live":
            # Priority 1a — Clock-driven In Progress (ALL sports)
            pill_label = "In Progress"
            pill_extra_cls = " badge-live"
            status_banner = '<p class="meta" style="margin-bottom:10px">Match underway &middot; Pre-game read locked for tracking.</p>'
        elif is_conf and sport in ("BBL", "WBBL"):
            # Priority 2 — Upgrade badge for BBL/WBBL
            pill_label = "Post-Toss"
            if cleaned_change and not is_no_change:
                status_banner = f'<div class="diff-box" style="margin-bottom:10px"><span class="diff-label">What changed</span>{esc(cleaned_change)}</div>'
            else:
                note_text = str(m.get("confirmationNote") or active_stage.get("confirmationNote") or "Post-toss confirmed: no changes, read stands.").strip()
                status_banner = f'<div class="diff-box" style="margin-bottom:10px;background:rgba(16,185,129,0.08)">{esc(note_text)}</div>'
        elif is_conf and sport in ("NRL", "NRLW"):
            # Priority 2 — Upgrade badge for NRL/NRLW
            pill_label = "Final Teams"
            if cleaned_change and not is_no_change:
                status_banner = f'<div class="diff-box" style="margin-bottom:10px"><span class="diff-label">What changed</span>{esc(cleaned_change)}</div>'
            else:
                note_text = str(m.get("confirmationNote") or active_stage.get("confirmationNote") or "Final teams confirmed: no changes, read stands.").strip()
                status_banner = f'<div class="diff-box" style="margin-bottom:10px;background:rgba(16,185,129,0.08)">{esc(note_text)}</div>'
        else:
            # Priority 3 — Default clean timestamp (no "Early Read" / "Pending" pill)
            raw_upd = format_syd_updated_label(m.get("updatedAt") or m.get("lastUpdated") or active_stage.get("updated") or "")
            pill_label = raw_upd if (not raw_upd or re.match(r"^updated\b", raw_upd, flags=re.I)) else f"Updated {raw_upd}"
            if not pill_label:
                pill_label = "Updated recently"
            if cleaned_change and not is_no_change:
                status_banner = f'<div class="diff-box" style="margin-bottom:10px"><span class="diff-label">What changed</span>{esc(cleaned_change)}</div>'
            else:
                status_banner = ""
        reads_lbl = format_read_label(sport, len(active_stage.get("reads") or []))
        stage_blocks = [render_stage_panel(active_stage, "Match Read", reads_lbl, status_banner)] if active_stage else []

        venue_local_line = format_venue_local_time(m)
        match_iso = str(m.get("startIso") or "")
        tipoff_line = venue_local_line
        related_html = render_related_html(
            [str(m.get("teamA") or "").lower(), str(m.get("teamB") or "").lower()],
            slug,
            results,
        )
        share_btn_html = render_share_btn(
            matchup,
            f"{matchup} — Free GameScript Read (no paywalls)",
            canonical,
        )
        active_is_live = _is_item_live(m, active_stage.get("reads") or [])
        live_badge_html = _render_live_badge() if active_is_live else ""
        live_note_html = _render_live_note_bar(m, active_stage.get("reads") or [])
        body = f"""    <div class="back-row">
      <a href="{SITE_URL}/">&larr; Live Slate</a>
      <span>&middot;</span>
      <a href="{SITE_URL}/archive/">Full Archive</a>
      {share_btn_html}
    </div>
    <section class="hero sport-card-accent {get_sport_class(sport)}" data-live-kind="match" data-live-slug="{esc(slug)}">
      <div class="hero-top">
        <span class="league-pill sport-pill {get_sport_class(sport)}">{get_sport_icon_svg(sport, 12)}{esc(m.get("leagueLabel") or sport)}</span>
        <span data-live-badge-slot="1">{live_badge_html}</span>
        <span class="badge-stage{pill_extra_cls}">{esc(pill_label)}</span>
      </div>
      <h1>{esc(matchup)}</h1>
      <p class="meta">{esc(tipoff_line)} &middot; {esc(m.get("venue"))}<span class="countdown-pill" data-countdown-iso="{esc(match_iso)}"></span></p><span class="your-time-tag" data-your-time-iso="{esc(match_iso)}" data-venue-time="{esc(venue_local_line)}" data-venue-tz="{esc(infer_venue_tz(m))}"></span>
      <div data-live-note-slot="1">{live_note_html}</div>
    </section>
{"".join(stage_blocks)}
{related_html}"""

        page_dir = matches_dir / slug
        page_dir.mkdir(parents=True, exist_ok=True)
        (page_dir / "index.html").write_text(render_static_shell(title, desc, canonical, body, extra_script=PREVIEW_TIME_JS + "\n" + STATIC_SHARE_JS + "\n" + STATIC_LIVE_HYDRATE_JS), encoding="utf-8")
        sitemap_entries.append((canonical, iso_date_only(m.get("startIso"), today_str)))
        match_pages_written += 1

    # 2. Historical results
    for r in results:
        slug = dated_match_slug(r)
        if slug in seen_slugs:
            continue
        seen_slugs.add(slug)
        matchup = str(r.get("match") or slug)
        league = str(r.get("league") or "")
        canonical = f"{SITE_URL}/matches/{slug}/"
        hits, leg_count, void_count = compute_result_tally(r)
        outcome = str(r.get("outcome") or "")
        badge_txt = format_result_badge_text(outcome, void_count)
        void_suffix = f" · {void_count} Void" if void_count > 0 else ""
        title = f"{matchup} Result ({hits}/{leg_count}) | GameScript"
        desc = f"Verified {league} result for {matchup}: {badge_txt} ({hits}/{leg_count} legs{void_suffix}). {r.get('note') or ''}".strip()[:158]

        badge_cls = "badge-void" if (outcome in ("Pending", "Void") or void_count > 0) else ("badge-hit" if outcome == "Hit" else "badge-miss")
        def _static_leg_html(leg: dict) -> str:
            if is_leg_void(leg):
                vr = str(leg.get("voidReason") or "Void").strip()
                return (
                    f'<div class="read-row">'
                    f'<span class="read-idx void" aria-label="Void">&#8856;</span>'
                    f'<div style="flex:1"><div class="read-player">{esc(leg.get("text"))}'
                    f'<span class="void-pill">VOID &middot; {esc(vr)}</span></div>'
                    f'<div class="meta" style="color:#F59E0B">Void &middot; {esc(vr)}</div></div>'
                    f'</div>'
                )
            ok = leg.get("hit") is True
            return (
                f'<div class="read-row">'
                f'<span class="read-idx {"" if ok else "miss"}">{"&#10003;" if ok else "&#10005;"}</span>'
                f'<div style="flex:1"><div class="read-player">{esc(leg.get("text"))}</div>'
                f'<div class="meta">{"Hit" if ok else "Missed"}</div></div>'
                f'</div>'
            )
        legs_html = "".join(_static_leg_html(leg) for leg in (r.get("legs") or []))
        related_html = render_related_html(extract_teams(matchup), slug, results)
        share_btn_html = render_share_btn(
            matchup,
            f"{matchup} — Free GameScript Read (no paywalls)",
            canonical,
        )
        body = f"""    <div class="back-row">
      <a href="{SITE_URL}/">&larr; Live Slate</a>
      <span>&middot;</span>
      <a href="{SITE_URL}/archive/">Full Archive</a>
      {share_btn_html}
    </div>
    <section class="hero sport-card-accent {get_sport_class(league)}">
      <div class="hero-top">
        <span class="league-pill sport-pill {get_sport_class(league)}">{get_sport_icon_svg(league, 12)}{esc(league)}</span>
        <span class="{badge_cls}">{esc(badge_txt)} &middot; {hits}/{leg_count}</span>
      </div>
      <h1>{esc(matchup)}</h1>
      <p class="meta">{esc(format_syd_date(r.get("startIso")))} &middot; {esc(r.get("venue"))}</p>
    </section>
    <section class="panel">
      <h2>Verified Result Breakdown <span class="panel-badge">{esc(format_read_label(league, len(r.get("legs") or []) or leg_count, r))} &middot; {hits}/{leg_count} Legs Hit{esc(void_suffix)}</span></h2>
      <p class="script-text">{esc(r.get("note"))}</p>
      <div>{legs_html}</div>
    </section>
{related_html}"""

        page_dir = matches_dir / slug
        page_dir.mkdir(parents=True, exist_ok=True)
        (page_dir / "index.html").write_text(render_static_shell(title, desc, canonical, body, extra_script=STATIC_SHARE_JS + "\n" + STATIC_LIVE_HYDRATE_JS), encoding="utf-8")
        sitemap_entries.append((canonical, iso_date_only(r.get("startIso"), today_str)))
        match_pages_written += 1

    # 2b. Editor's Picks static pages (kept strictly separate from core model stats)
    editor_pages_written = 0
    for ep in editor_picks:
        slug = editor_pick_slug(ep)
        if slug in seen_slugs:
            continue
        seen_slugs.add(slug)
        matchup = str(ep.get("match") or slug)
        league = str(ep.get("league") or "")
        canonical = f"{SITE_URL}/matches/{slug}/"
        hits, leg_count, void_count = compute_result_tally(ep)
        outcome = str(ep.get("outcome") or "")
        badge_txt = format_result_badge_text(outcome, void_count)
        void_suffix = f" · {void_count} Void" if void_count > 0 else ""
        raw_legs_n = len(ep.get("legs") or []) or leg_count
        ep_label = f"{raw_legs_n}-Leg Editor's Pick"
        is_pending_ep = outcome == "Pending"
        ep_hero_badge = badge_txt if is_pending_ep else f"{badge_txt} · {hits}/{leg_count}"
        ep_panel_badge = (
            f"{ep_label} · {raw_legs_n} {'leg' if raw_legs_n == 1 else 'legs'} · Pending"
            if is_pending_ep
            else f"{ep_label} · {hits}/{leg_count} Legs Hit{void_suffix}"
        )
        title = (
            f"{matchup} — Editor's Pick (Pending) | GameScript"
            if is_pending_ep
            else f"{matchup} — Editor's Pick ({hits}/{leg_count}) | GameScript"
        )
        desc = (
            f"Pre-match {ep_label} ({league}) for {matchup}: {raw_legs_n} legs · Pending."
            if is_pending_ep
            else f"Editor's Pick ({league}) for {matchup}: {badge_txt} ({hits}/{leg_count} legs{void_suffix})."
        )[:158]

        badge_cls = "badge-void" if (outcome in ("Pending", "Void") or void_count > 0) else ("badge-hit" if outcome == "Hit" else "badge-miss")
        def _ep_leg_html(leg: dict, leg_idx: int) -> str:
            if is_leg_void(leg):
                vr = str(leg.get("voidReason") or "Void").strip()
                return (
                    f'<div class="read-row">'
                    f'<span class="read-idx void" aria-label="Void">&#8856;</span>'
                    f'<div style="flex:1"><div class="read-player">{esc(leg.get("text"))}'
                    f'<span class="void-pill">VOID &middot; {esc(vr)}</span></div>'
                    f'<div class="meta" style="color:#F59E0B">Void &middot; {esc(vr)}</div></div>'
                    f'</div>'
                )
            if is_pending_ep:
                lst = str(leg.get("liveState") or "").strip().lower()
                st_lbl = "Live" if lst == "live" else ("Hit" if lst == "hit" else ("Miss" if lst == "miss" else ("Void" if lst == "void" else "Pending")))
                st_col = "#6EE7B7" if lst in ("live", "hit") else ("#FECACA" if lst == "miss" else "#FCD34D")
                idx_html = _live_leg_idx_html(leg, leg_idx + 1, True) if lst else '<span class="read-idx void" data-live-icon="1" aria-label="Pending">&#9675;</span>'
                return (
                    f'<div class="read-row" data-live-leg-idx="{leg_idx}">'
                    f'{idx_html}'
                    f'<div style="flex:1"><div class="read-player">{esc(leg.get("text"))}</div>'
                    f'<div class="meta" style="color:{st_col};display:flex;align-items:center;flex-wrap:wrap;gap:6px;"><span data-live-state-label="1">{st_lbl}</span><span data-live-stat-slot="1">{_render_live_stat_pill(leg)}</span></div></div>'
                    f'</div>'
                )
            ok = leg.get("hit") is True
            return (
                f'<div class="read-row">'
                f'<span class="read-idx {"" if ok else "miss"}">{"&#10003;" if ok else "&#10005;"}</span>'
                f'<div style="flex:1"><div class="read-player">{esc(leg.get("text"))}</div>'
                f'<div class="meta">{"Hit" if ok else "Missed"}</div></div>'
                f'</div>'
            )
        legs_html = "".join(_ep_leg_html(leg, i) for i, leg in enumerate(ep.get("legs") or []))
        share_btn_html = render_share_btn(
            matchup,
            f"{matchup} — Free GameScript Editor's Pick (no paywalls)",
            canonical,
        )
        body = f"""    <div class="back-row">
      <a href="{SITE_URL}/">&larr; Live Slate</a>
      <span>&middot;</span>
      <a href="{SITE_URL}/archive/#editor-picks">Editor&#39;s Picks Archive</a>
      {share_btn_html}
    </div>
    <section class="hero sport-card-accent {get_sport_class(league)}" data-live-kind="editor" data-live-slug="{esc(slug)}">
      <div class="hero-top">
        <span class="league-pill sport-pill {get_sport_class(league)}">{get_sport_icon_svg(league, 12)}{esc(league)}</span>
        <span class="badge-editor">Editor&#39;s Pick</span>
        <span data-live-badge-slot="1">{_render_live_badge() if _is_item_live(ep, ep.get("legs") or []) else ""}</span>
        <span class="{badge_cls}">{esc(ep_hero_badge)}</span>
      </div>
      <h1>{esc(matchup)}</h1>
      <p class="meta">{esc(format_syd_date(ep.get("startIso")))} &middot; {esc(ep.get("venue"))}</p>
      <p class="meta" style="margin-top:6px">Personal editor selection. Past results do not indicate future outcomes.</p>
      <div data-live-note-slot="1">{_render_live_note_bar(ep, ep.get("legs") or [])}</div>
    </section>
    <section class="panel">
      <h2>Editor&#39;s Pick Breakdown <span class="panel-badge">{esc(ep_panel_badge)}</span></h2>
      <p class="script-text">{esc(ep.get("note"))}</p>
      <div>{legs_html}</div>
    </section>"""

        page_dir = matches_dir / slug
        page_dir.mkdir(parents=True, exist_ok=True)
        (page_dir / "index.html").write_text(render_static_shell(title, desc, canonical, body, extra_script=STATIC_SHARE_JS), encoding="utf-8")
        sitemap_entries.append((canonical, iso_date_only(ep.get("startIso"), today_str)))
        editor_pages_written += 1

    # 3. Archive page
    full_hits = sum(1 for r in results if r.get("outcome") == "Hit")
    legs_hit = sum(compute_result_tally(r)[0] for r in results)
    legs_total = sum(compute_result_tally(r)[1] for r in results)
    all_time_summary = (
        f"{full_hits}/{len(results)} Full Hits · {legs_hit}/{legs_total} Legs Hit"
        if results else "0 Results"
    )

    filter_labels = ["All", "Cricket", "NRL", "AFL", "A-League", "NBA", "NFL"]
    filters_html = "".join(
        f'<button type="button" class="filter-btn {("" if lbl == "All" else get_sport_class(lbl))} {"active" if i == 0 else ""}" data-filter="{esc(lbl)}">{("" if lbl == "All" else get_sport_icon_svg(lbl, 12))}{esc(lbl)}</button>'
        for i, lbl in enumerate(filter_labels)
    )

    chevron_svg = (
        '<svg width="16" height="16" viewBox="0 0 24 24" fill="none" stroke="currentColor" '
        'stroke-width="2.4" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">'
        '<polyline points="6 9 12 15 18 9"></polyline></svg>'
    )

    def _archive_card_html(r: dict, source: str, slug_val: str) -> str:
        lg = str(r.get("league") or "")
        sc = get_sport_class(lg)
        hits, leg_count, void_count = compute_result_tally(r)
        outcome = str(r.get("outcome") or "")
        is_hit = outcome == "Hit"
        is_void_card = outcome == "Void"
        badge_cls = "badge-void" if (outcome == "Pending" or is_void_card or void_count > 0) else ("badge-hit" if is_hit else "badge-miss")
        badge_txt = format_result_badge_text(outcome, void_count)
        note_text = str(r.get("note") or "")
        note_html = f'<p class="archive-note">{esc(note_text)}</p>' if note_text else ""
        date_part = format_archive_date(r.get("startIso"))
        round_part = extract_round_label(r)
        meta_parts = [esc(date_part)]
        if round_part:
            meta_parts.append(esc(round_part))
        raw_legs_n = len(r.get("legs") or []) or leg_count
        if outcome == "Pending":
            meta_parts.append(f"{raw_legs_n} {'leg' if raw_legs_n == 1 else 'legs'}")
            meta_parts.append("Pending")
        else:
            meta_parts.append(f"{hits}/{leg_count} legs")
            if void_count > 0:
                meta_parts.append(f"{void_count} Void")
        lbl_text = f"{raw_legs_n}-Leg Editor's Pick" if source == "editor" else format_read_label(lg, raw_legs_n, r)
        meta_parts.append(esc(lbl_text))
        archive_meta_html = " &middot; ".join(meta_parts)
        def _arch_leg_html(leg: dict) -> str:
            if is_leg_void(leg):
                vr = str(leg.get("voidReason") or "Void").strip()
                return (
                    f'<div class="archive-leg void">'
                    f'<span class="leg-icon-void" aria-label="Void">&#8856;</span>'
                    f'<span>{esc(leg.get("text"))}<span class="void-pill">VOID &middot; {esc(vr)}</span></span>'
                    f'</div>'
                )
            if outcome == "Pending":
                return (
                    f'<div class="archive-leg">'
                    f'<span class="leg-icon-void" style="color:#FCD34D" aria-label="Pending">&#9675;</span>'
                    f'<span>{esc(leg.get("text"))}</span>'
                    f'</div>'
                )
            ok = leg.get("hit") is True
            return (
                f'<div class="archive-leg{"" if ok else " missed"}">'
                f'<span class="{"leg-icon-hit" if ok else "leg-icon-miss"}" aria-label="{"Hit" if ok else "Missed"}">'
                f'{"&#10003;" if ok else "&#10005;"}</span>'
                f'<span>{esc(leg.get("text"))}</span>'
                f'</div>'
            )
        _legs_list = r.get("legs") or []
        _has_grp = any(isinstance(lg_i, dict) and lg_i.get("sport") and lg_i.get("match") for lg_i in _legs_list)
        if _has_grp:
            _parts = []
            _last_grp = None
            for _lg_i in _legs_list:
                _gk = (str(_lg_i.get("sport") or ""), str(_lg_i.get("match") or "")) if isinstance(_lg_i, dict) else ("", "")
                if _gk[0] and _gk[1] and _gk != _last_grp:
                    _parts.append(f'<div style="font-size:0.7rem;font-weight:800;letter-spacing:0.04em;text-transform:uppercase;color:#94a3b8;margin:8px 0 4px;">{esc(_gk[0])} &middot; {esc(_gk[1])}</div>')
                    _last_grp = _gk
                _parts.append(_arch_leg_html(_lg_i))
            legs_markup = "".join(_parts)
        else:
            legs_markup = "".join(_arch_leg_html(leg) for leg in _legs_list)
        ep_pill_html = '<span class="editor-pick-pill">Editor&#39;s Pick</span>' if source == "editor" else ""
        return (
            f'<div class="archive-card sport-card-accent {sc}" '
            f'data-source="{esc(source)}" data-league="{esc(lg)}" '
            f'data-pending="{1 if outcome == "Pending" else 0}" data-hit="{1 if is_hit else 0}" data-hits="{hits}" data-legs="{leg_count}">'
            f'<button type="button" class="archive-toggle" aria-expanded="false">'
            f'<div class="archive-main">'
            f'<div class="archive-title"><span class="league-pill sport-pill {sc}">{get_sport_icon_svg(lg, 11)}{esc(lg)}</span>'
            f'{ep_pill_html}'
            f'<span>{esc(r.get("match"))}</span></div>'
            f'<div class="archive-meta">{archive_meta_html}</div>' 
            f'</div>'
            f'<div class="archive-right">'
            f'<span class="{badge_cls}">{esc(badge_txt)}</span>'
            f'<span class="archive-chevron">{chevron_svg}</span>'
            f'</div>'
            f'</button>'
            f'<div class="archive-body">'
            f'{note_html}'
            f'{legs_markup}'
            f'<a class="archive-full-link" href="{SITE_URL}/matches/{esc(slug_val)}/">Open full result page &rarr;</a>'
            f'</div>'
            f'</div>'
        )

    def _arch_sort_key(item_tuple: tuple[dict, str, str]) -> float:
        try:
            return parse_iso_timestamp(str(item_tuple[0].get("startIso") or "")).timestamp()
        except Exception:
            return 0.0

    combined_archive_items = (
        [(r, "model", dated_match_slug(r)) for r in results]
        + [(ep, "editor", editor_pick_slug(ep)) for ep in editor_picks]
    )
    combined_archive_items.sort(key=_arch_sort_key, reverse=True)
    archive_rows_html = "".join(_archive_card_html(item, src, slug_val) for item, src, slug_val in combined_archive_items)
    source_tabs_html = (
        '<div class="ed-toggle-row" id="archiveSourceTabs" role="tablist" aria-label="Results source">'
        '<button type="button" class="ed-toggle-btn active" data-source-tab="model" role="tab" aria-selected="true">GameScript Reads</button>'
        '<button type="button" class="ed-toggle-btn" data-source-tab="editor" role="tab" aria-selected="false">Editor&#39;s Picks</button>'
        '</div>'
        if editor_picks else ""
    )

    archive_body = f"""    <div class="back-row"><a href="{SITE_URL}/">&larr; Back to Live Slate</a></div>
    <section class="hero">
      <h1>GameScript Results Archive</h1>
      <p class="meta">Complete permanent log of verified reads (including pre-launch test runs before 28 Dec 2026). Past results do not indicate future outcomes.</p>
      <span class="summary-pill" id="archiveSummary">{esc(all_time_summary)}</span>
    </section>
    {source_tabs_html}
    <div class="archive-filters" id="archiveFilters" role="tablist" aria-label="Filter archive by sport">{filters_html}</div>
    <div id="archiveList">{archive_rows_html}</div>
    <p class="meta" id="archiveEmpty" style="display:none;padding:18px 0;text-align:center">No archived results for this sport yet.</p>"""

    archive_js = """  <script>
    (function () {
      var CRICKET = ["BBL", "WBBL", "Cricket-INTL", "Test", "ODI", "T20I"];
      var RL = ["NRL", "NRLW", "RLWC", "Women's WC", "State of Origin"];
      var activeSource = "model";
      var activeFilter = "All";
      var btns = document.querySelectorAll(".filter-btn");
      var tabBar = document.getElementById("archiveSourceTabs");
      var tabBtns = tabBar ? tabBar.querySelectorAll("[data-source-tab]") : [];
      var cards = Array.prototype.slice.call(document.querySelectorAll(".archive-card"));
      var summaryEl = document.getElementById("archiveSummary");
      var emptyEl = document.getElementById("archiveEmpty");

      function syncTabButtons() {
        tabBtns.forEach(function (b) {
          var isOn = (b.getAttribute("data-source-tab") || "model") === activeSource;
          b.classList.toggle("active", isOn);
          b.setAttribute("aria-selected", isOn ? "true" : "false");
        });
      }

      if (tabBar) {
        var params = new URLSearchParams(window.location.search || "");
        var hash = (window.location.hash || "").toLowerCase();
        if (hash === "#editor-picks" || params.get("tab") === "editor") {
          activeSource = "editor";
          syncTabButtons();
        }
      }

      function matchesSport(filter, league) {
        if (filter === "All") return true;
        if (filter === "Cricket") return CRICKET.indexOf(league) !== -1;
        if (filter === "NRL") return RL.indexOf(league) !== -1;
        return league === filter;
      }

      function render() {
        var shown = 0, count = 0, full = 0, lHit = 0, lTot = 0, pending = 0;
        cards.forEach(function (card) {
          var src = card.getAttribute("data-source") || "model";
          var isPend = card.getAttribute("data-pending") === "1";
          var matchSrc = (src === activeSource);
          var show = matchSrc && matchesSport(activeFilter, card.getAttribute("data-league") || "");
          card.style.display = show ? "" : "none";
          if (show) {
            shown++;
            if (src !== activeSource) return;
            if (card.getAttribute("data-pending") === "1") { pending++; return; }
            count++;
            lHit += Number(card.getAttribute("data-hits") || 0);
            lTot += Number(card.getAttribute("data-legs") || 0);
            if (card.getAttribute("data-hit") === "1") full++;
          }
        });
        emptyEl.style.display = shown ? "none" : "block";
        var pSuf = pending > 0 ? (" · " + pending + " Pending") : "";
        summaryEl.textContent = count
          ? (full + "/" + count + " Full Hits · " + lHit + "/" + lTot + " Legs Hit" + pSuf)
          : (pending > 0 ? (pending + " Pending") : "0 Results");
      }

      if (tabBar) {
        tabBar.addEventListener("click", function (e) {
          var tb = e.target.closest("[data-source-tab]");
          if (!tb) return;
          activeSource = tb.getAttribute("data-source-tab") || "model";
          syncTabButtons();
          if (window.history && window.history.replaceState) {
            var nextUrl = activeSource === "editor"
              ? (window.location.pathname + "#editor-picks")
              : window.location.pathname;
            window.history.replaceState(null, "", nextUrl);
          }
          render();
        });
      }

      document.getElementById("archiveFilters").addEventListener("click", function (e) {
        var btn = e.target.closest("[data-filter]");
        if (!btn) return;
        activeFilter = btn.getAttribute("data-filter") || "All";
        btns.forEach(function (b) { b.classList.toggle("active", b === btn); });
        render();
      });

      document.getElementById("archiveList").addEventListener("click", function (e) {
        var tog = e.target.closest(".archive-toggle");
        if (!tog) return;
        var card = tog.closest(".archive-card");
        if (!card) return;
        var isOpen = card.classList.toggle("open");
        tog.setAttribute("aria-expanded", isOpen ? "true" : "false");
      });

      render();
    })();
  </script>"""

    (archive_dir / "index.html").write_text(
        render_static_shell(
            "Results Archive | GameScript",
            "Complete transparent archive of GameScript sports previews and verified player-stat results.",
            f"{SITE_URL}/archive/",
            archive_body,
            archive_js,
            active_nav="archive",
        ),
        encoding="utf-8",
    )

    # 4. sitemap.xml & robots.txt
    url_nodes = "\n".join(
        f"  <url><loc>{esc(u)}</loc><lastmod>{esc(lm)}</lastmod></url>"
        for u, lm in sitemap_entries
    )
    sitemap_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        f"{url_nodes}\n"
        "</urlset>\n"
    )
    (out_dir / "sitemap.xml").write_text(sitemap_xml, encoding="utf-8")
    (out_dir / "robots.txt").write_text(
        f"User-agent: *\nAllow: /\nSitemap: {SITE_URL}/sitemap.xml\n",
        encoding="utf-8",
    )
    return {"match_pages": match_pages_written, "editor_pages": editor_pages_written, "sitemap_urls": len(sitemap_entries)}


# =====================================================================
# Zero-token ESPN Public JSON Auto-Settler (NBA, NFL, A-League)
# NOTE: ESPNcricinfo hs-consumer-api returns HTTP 403 Forbidden from
# standard HTTP requests without browser auth, so BBL/WBBL/Cricket-INTL
# are intentionally left to the Gemini pass.
# =====================================================================
ESPN_PLAIN_UA = "GameScriptBot/1.0"
ESPN_CURL_UA = "curl/8.5.0"
ESPN_BROWSER_UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
ESPN_SPORT_PATHS: dict[str, str] = {
    "NBA": "basketball/nba",
    "NFL": "football/nfl",
    "A-League": "soccer/aus.1",
}


def _read_json_url(url: str, user_agent: str, timeout: int = 15) -> dict:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": user_agent,
            "Accept": "application/json",
            "Accept-Encoding": "gzip",
            "Connection": "close",
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read()
        if resp.headers.get("Content-Encoding", "").lower() == "gzip":
            raw = gzip.decompress(raw)
        data = json.loads(raw.decode("utf-8"))
        if not isinstance(data, dict):
            raise ValueError(f"Expected JSON object from {url}")
        return data


def fetch_espn_json(path: str, timeout: int = 15) -> dict | None:
    """Fetch ESPN public JSON with site.web.api.espn.com primary and 403 fallback chain."""
    if not path.startswith("/"):
        path = "/" + path

    attempts: list[tuple[str, str]] = [
        (f"https://site.web.api.espn.com{path}", ESPN_PLAIN_UA),
        (f"https://site.web.api.espn.com{path}", ESPN_BROWSER_UA),
        (f"https://site.api.espn.com{path}", ESPN_CURL_UA),
    ]
    last_exc: Exception | None = None
    for idx, (url, ua) in enumerate(attempts, 1):
        try:
            data = _read_json_url(url, ua, timeout=timeout)
            return data
        except urllib.error.HTTPError as exc:
            last_exc = exc
            if exc.code == 403 and idx < len(attempts):
                continue
            print(f"ESPN fetch failed ({url}, attempt {idx}): HTTP {exc.code} {exc.reason}", flush=True)
            if exc.code != 403:
                return None
        except Exception as exc:
            last_exc = exc
            print(f"ESPN fetch skipped ({url}, attempt {idx}): {type(exc).__name__}: {exc}", flush=True)
            return None

    # Attempt 4 (scoreboard-only fallback via cdn.espn.com for NBA/NFL if all 3 returned 403)
    if "/scoreboard" in path:
        cdn_map = {
            "/sports/basketball/nba/scoreboard": "https://cdn.espn.com/core/nba/scoreboard?xhr=1&limit=50",
            "/sports/football/nfl/scoreboard": "https://cdn.espn.com/core/nfl/scoreboard?xhr=1&limit=50",
        }
        for key, cdn_url in cdn_map.items():
            if key in path:
                try:
                    cdn_data = _read_json_url(cdn_url, ESPN_BROWSER_UA, timeout=timeout)
                    sb_data = (cdn_data.get("content") or {}).get("sbData")
                    if isinstance(sb_data, dict):
                        return sb_data
                except Exception as exc:
                    last_exc = exc
                break

    print(f"ESPN fetch exhausted fallbacks ({path}): {type(last_exc).__name__}: {last_exc}", flush=True)
    return None


def _norm_token(s: str) -> str:
    decomposed = unicodedata.normalize("NFKD", str(s or ""))
    ascii_only = "".join(ch for ch in decomposed if not unicodedata.combining(ch))
    return re.sub(r"[^a-z0-9]+", " ", ascii_only.lower()).strip()


def _team_matches(team_name: str, espn_team: dict) -> bool:
    t = _norm_token(team_name)
    if not t:
        return False
    t_tokens = set(t.split())
    candidates = [
        espn_team.get("displayName"),
        espn_team.get("shortDisplayName"),
        espn_team.get("name"),
        espn_team.get("location"),
        espn_team.get("abbreviation"),
    ]
    for c in candidates:
        nc = _norm_token(c or "")
        if not nc:
            continue
        if nc == t or (len(nc) >= 4 and nc in t) or (len(t) >= 4 and t in nc):
            return True
        c_tokens = set(nc.split())
        if len(nc) >= 4 and len(t_tokens & c_tokens) >= 1 and (len(c_tokens) == 1 or len(t_tokens & c_tokens) >= 2):
            # Avoid matching generic city-only collisions like "Melbourne" between City and Victory
            if nc not in {"melbourne", "sydney", "new york", "los angeles", "western"}:
                return True
    return False


def _espn_event_is_final(ev: dict) -> bool:
    st_type = ((ev.get("status") or {}).get("type") or {})
    if st_type.get("completed") is True:
        return True
    name = str(st_type.get("name") or "").upper()
    return name in {"STATUS_FINAL", "STATUS_FULL_TIME"}


def _espn_find_final_event(m: dict, scoreboard_cache: dict[tuple[str, str], list[dict]]) -> dict | None:
    sport = str(m.get("sport") or "")
    path = ESPN_SPORT_PATHS.get(sport)
    if not path or not m.get("startIso"):
        return None
    try:
        start_utc = parse_iso_timestamp(str(m["startIso"])).astimezone(dt.timezone.utc)
    except Exception:
        return None

    team_a = str(m.get("teamA") or "")
    team_b = str(m.get("teamB") or "")
    for offset_days in (0, -1, 1):
        d_str = (start_utc + dt.timedelta(days=offset_days)).strftime("%Y%m%d")
        key = (sport, d_str)
        if key not in scoreboard_cache:
            sb_path = f"/apis/site/v2/sports/{path}/scoreboard?dates={d_str}"
            sb = fetch_espn_json(sb_path)
            scoreboard_cache[key] = list((sb or {}).get("events") or [])
        for ev in scoreboard_cache[key]:
            comps = ev.get("competitions") or []
            if not comps:
                continue
            competitors = comps[0].get("competitors") or []
            if len(competitors) < 2:
                continue
            t0 = competitors[0].get("team") or {}
            t1 = competitors[1].get("team") or {}
            if (_team_matches(team_a, t0) and _team_matches(team_b, t1)) or (
                _team_matches(team_a, t1) and _team_matches(team_b, t0)
            ):
                if _espn_event_is_final(ev):
                    return ev
                return None
    return None


def _parse_made(val: str) -> float | None:
    s = str(val or "").strip()
    m = re.match(r"^(\d+)(?:[-/]\d+)?$", s)
    return float(m.group(1)) if m else None


def _parse_num(val: object) -> float | None:
    try:
        return float(str(val).strip())
    except Exception:
        return None


def _extract_espn_player_stats(sport: str, summary: dict) -> dict[str, dict[str, float]]:
    """Return mapping of normalized player name -> stat dict for NBA, NFL, or A-League."""
    players: dict[str, dict[str, float]] = {}

    if sport == "NBA":
        for team_block in ((summary.get("boxscore") or {}).get("players") or []):
            for grp in (team_block.get("statistics") or []):
                labels = [str(x).upper() for x in (grp.get("labels") or [])]
                for ath in (grp.get("athletes") or []):
                    name = _norm_token(((ath.get("athlete") or {}).get("displayName") or ""))
                    if not name:
                        continue
                    stats_arr = ath.get("stats") or []
                    by_lbl = {labels[i]: stats_arr[i] for i in range(min(len(labels), len(stats_arr)))}
                    pts = _parse_num(by_lbl.get("PTS"))
                    reb = _parse_num(by_lbl.get("REB"))
                    ast = _parse_num(by_lbl.get("AST"))
                    stl = _parse_num(by_lbl.get("STL"))
                    blk = _parse_num(by_lbl.get("BLK"))
                    threes = _parse_made(by_lbl.get("3PT", ""))
                    d: dict[str, float] = {}
                    if pts is not None:
                        d["pts"] = pts
                    if reb is not None:
                        d["reb"] = reb
                    if ast is not None:
                        d["ast"] = ast
                    if stl is not None:
                        d["stl"] = stl
                    if blk is not None:
                        d["blk"] = blk
                    if threes is not None:
                        d["threes"] = threes
                    if pts is not None and reb is not None and ast is not None:
                        d["pra"] = pts + reb + ast
                    if pts is not None and reb is not None:
                        d["pr"] = pts + reb
                    if pts is not None and ast is not None:
                        d["pa"] = pts + ast
                    if reb is not None and ast is not None:
                        d["ra"] = reb + ast
                    dd_cats = sum(1 for v in (pts, reb, ast, stl, blk) if v is not None and v >= 10)
                    if pts is not None and reb is not None and ast is not None:
                        d["dd"] = 1.0 if dd_cats >= 2 else 0.0
                    if d:
                        players[name] = d

    elif sport == "NFL":
        for team_block in ((summary.get("boxscore") or {}).get("players") or []):
            for grp in (team_block.get("statistics") or []):
                gname = str(grp.get("name") or "").lower()
                labels = [str(x).upper() for x in (grp.get("labels") or [])]
                for ath in (grp.get("athletes") or []):
                    name = _norm_token(((ath.get("athlete") or {}).get("displayName") or ""))
                    if not name:
                        continue
                    stats_arr = ath.get("stats") or []
                    by_lbl = {labels[i]: stats_arr[i] for i in range(min(len(labels), len(stats_arr)))}
                    d = players.setdefault(name, {})
                    if gname == "passing":
                        yds = _parse_num(by_lbl.get("YDS"))
                        td = _parse_num(by_lbl.get("TD"))
                        inter = _parse_num(by_lbl.get("INT"))
                        comp = _parse_made(by_lbl.get("C/ATT", ""))
                        if yds is not None:
                            d["pass_yds"] = yds
                        if td is not None:
                            d["pass_td"] = td
                        if inter is not None:
                            d["pass_int"] = inter
                        if comp is not None:
                            d["pass_comp"] = comp
                    elif gname == "rushing":
                        yds = _parse_num(by_lbl.get("YDS"))
                        td = _parse_num(by_lbl.get("TD"))
                        if yds is not None:
                            d["rush_yds"] = yds
                        if td is not None:
                            d["rush_td"] = td
                    elif gname == "receiving":
                        rec = _parse_num(by_lbl.get("REC"))
                        yds = _parse_num(by_lbl.get("YDS"))
                        td = _parse_num(by_lbl.get("TD"))
                        if rec is not None:
                            d["rec"] = rec
                        if yds is not None:
                            d["rec_yds"] = yds
                        if td is not None:
                            d["rec_td"] = td
        for d in players.values():
            if "rush_td" in d or "rec_td" in d:
                d["anytime_td"] = d.get("rush_td", 0.0) + d.get("rec_td", 0.0)
            if "rush_yds" in d or "rec_yds" in d:
                d["rush_rec_yds"] = d.get("rush_yds", 0.0) + d.get("rec_yds", 0.0)

    elif sport == "A-League":
        for team_roster in (summary.get("rosters") or []):
            for entry in (team_roster.get("roster") or []):
                name = _norm_token(((entry.get("athlete") or {}).get("displayName") or ""))
                if not name:
                    continue
                d = {}
                for st in (entry.get("stats") or []):
                    sn = str(st.get("name") or "")
                    val = _parse_num(st.get("value"))
                    if val is None:
                        continue
                    if sn == "totalShots":
                        d["shots"] = val
                    elif sn == "shotsOnTarget":
                        d["sot"] = val
                    elif sn == "totalGoals":
                        d["goals"] = val
                    elif sn == "goalAssists":
                        d["assists"] = val
                    elif sn == "foulsCommitted":
                        d["fouls"] = val
                    elif sn == "yellowCards":
                        d["yellow_cards"] = val
                    elif sn == "redCards":
                        d["red_cards"] = val
                    elif sn == "saves":
                        d["saves"] = val
                if d:
                    players[name] = d

    return players


def _lookup_player_stats(player_name: str, player_map: dict[str, dict[str, float]]) -> dict[str, float] | None:
    target = _norm_token(player_name)
    if not target:
        return None
    if target in player_map:
        return player_map[target]
    t_parts = target.split()
    if len(t_parts) >= 2:
        first, last = t_parts[0], t_parts[-1]
        matches = [
            st for k, st in player_map.items()
            if k.split()[-1:] == [last] and (k.startswith(first[:3]) or first in k)
        ]
        if len(matches) == 1:
            return matches[0]
    return None


def _evaluate_player_angle(sport: str, angle: str, pstats: dict[str, float]) -> tuple[bool, str] | None:
    """Evaluate a simple verifiable player stat leg. Returns (hit, stat_text) or None if unparseable."""
    a = str(angle or "").strip()
    low = a.lower()

    # Special boolean legs
    if sport == "NBA" and "double-double" in low or "double double" in low:
        if "dd" in pstats:
            hit = pstats["dd"] >= 1.0
            return hit, ("double-double" if hit else "no double-double")
        return None
    if sport == "NFL" and ("anytime td" in low or "anytime touchdown" in low or "1+ td" in low):
        if "anytime_td" in pstats:
            v = int(pstats["anytime_td"])
            return v >= 1, f"{v} TD"
        return None

    # Parse numeric threshold: "20+ Points", "Over 19.5 Points", "Under 7.5 Rebounds"
    m = re.match(r"^(?:(over|under)\s+)?(\d+(?:\.\d+)?)(\+)?\s+(.+)$", a, flags=re.I)
    if not m:
        return None
    direction = (m.group(1) or "").lower()
    threshold = float(m.group(2))
    stat_label = m.group(4).strip().lower()

    if direction == "under":
        cmp_fn = lambda actual: actual < threshold
    elif direction == "over":
        cmp_fn = lambda actual: actual > threshold
    else:
        cmp_fn = lambda actual: actual >= threshold

    stat_key: str | None = None
    unit = ""
    if sport == "NBA":
        if "pts+reb+ast" in stat_label or re.search(r"\bpra\b", stat_label):
            stat_key, unit = "pra", "PRA"
        elif "pts+reb" in stat_label or re.search(r"\bpr\b", stat_label):
            stat_key, unit = "pr", "PR"
        elif "pts+ast" in stat_label or re.search(r"\bpa\b", stat_label):
            stat_key, unit = "pa", "PA"
        elif "reb+ast" in stat_label or re.search(r"\bra\b", stat_label):
            stat_key, unit = "ra", "RA"
        elif "three" in stat_label or "3pt" in stat_label or "3-pointer" in stat_label or "3pm" in stat_label:
            stat_key, unit = "threes", "3PM"
        elif "point" in stat_label or stat_label in {"pts"}:
            stat_key, unit = "pts", "pts"
        elif "rebound" in stat_label or stat_label in {"reb", "rebs"}:
            stat_key, unit = "reb", "reb"
        elif "assist" in stat_label or stat_label in {"ast", "asts"}:
            stat_key, unit = "ast", "ast"
        elif "steal" in stat_label or stat_label in {"stl"}:
            stat_key, unit = "stl", "stl"
        elif "block" in stat_label or stat_label in {"blk"}:
            stat_key, unit = "blk", "blk"
    elif sport == "NFL":
        if "pass" in stat_label and "yard" in stat_label:
            stat_key, unit = "pass_yds", "pass yds"
        elif "pass" in stat_label and ("td" in stat_label or "touchdown" in stat_label):
            stat_key, unit = "pass_td", "pass TD"
        elif "pass" in stat_label and "comp" in stat_label:
            stat_key, unit = "pass_comp", "comp"
        elif "rush" in stat_label and "rec" in stat_label and "yard" in stat_label:
            stat_key, unit = "rush_rec_yds", "rush+rec yds"
        elif "rush" in stat_label and "yard" in stat_label:
            stat_key, unit = "rush_yds", "rush yds"
        elif "rush" in stat_label and ("td" in stat_label or "touchdown" in stat_label):
            stat_key, unit = "rush_td", "rush TD"
        elif "rec" in stat_label and "yard" in stat_label:
            stat_key, unit = "rec_yds", "rec yds"
        elif "rec" in stat_label and ("td" in stat_label or "touchdown" in stat_label):
            stat_key, unit = "rec_td", "rec TD"
        elif "reception" in stat_label or stat_label in {"rec", "catches"}:
            stat_key, unit = "rec", "rec"
        elif "td" in stat_label or "touchdown" in stat_label:
            stat_key, unit = "anytime_td", "TD"
    elif sport == "A-League":
        if "shot on target" in stat_label or "shots on target" in stat_label or stat_label == "sot":
            stat_key, unit = "sot", "SOT"
        elif "shot" in stat_label:
            stat_key, unit = "shots", "shots"
        elif "goal" in stat_label:
            stat_key, unit = "goals", "goals"
        elif "assist" in stat_label:
            stat_key, unit = "assists", "ast"
        elif "foul" in stat_label:
            stat_key, unit = "fouls", "fouls"
        elif "yellow" in stat_label:
            stat_key, unit = "yellow_cards", "YC"
        elif "save" in stat_label:
            stat_key, unit = "saves", "saves"

    if not stat_key or stat_key not in pstats:
        return None
    actual = pstats[stat_key]
    actual_disp = str(int(actual)) if actual == int(actual) else f"{actual:.1f}"
    return bool(cmp_fn(actual)), f"{actual_disp} {unit}"


def _format_score_line(ev: dict) -> str:
    comps = ev.get("competitions") or []
    if not comps:
        return ""
    competitors = comps[0].get("competitors") or []
    parts = []
    for c in competitors:
        abbr = ((c.get("team") or {}).get("abbreviation") or "").strip()
        score = str(c.get("score") or "").strip()
        if abbr and score:
            parts.append(f"{abbr} {score}")
    return " - ".join(parts)


def _evaluate_aleague_team_angle(m: dict, rd: dict, ev: dict) -> tuple[bool, str] | None:
    """Evaluate A-League team/match angles directly from the ESPN final score."""
    comps = ev.get("competitions") or []
    if not comps:
        return None
    competitors = comps[0].get("competitors") or []
    if len(competitors) < 2:
        return None
    scores_by_team: list[tuple[dict, int]] = []
    for c in competitors:
        try:
            sc = int(float(str(c.get("score") or "0").strip()))
        except Exception:
            return None
        scores_by_team.append((c.get("team") or {}, sc))
    total_goals = scores_by_team[0][1] + scores_by_team[1][1]
    both_scored = scores_by_team[0][1] >= 1 and scores_by_team[1][1] >= 1

    ang = str(rd.get("angle") or "").strip().lower()
    subject = str(rd.get("player") or "").strip()

    # Hand off half-specific, corner, and card/booking angles to Gemini settlement
    # because ESPN's scoreboard final score does not expose those stats reliably.
    if any(tok in ang for tok in ("half", "1h", "2h", "corner", "card", "booking", "yellow", "red card")):
        return None

    def _subject_score() -> tuple[int, int] | None:
        for idx_t, (tm, sc) in enumerate(scores_by_team):
            if _team_matches(subject, tm):
                opp_sc = scores_by_team[1 - idx_t][1]
                return sc, opp_sc
        return None

    # Both Teams to Score
    if "both teams to score" in ang or ang == "btts" or "btts yes" in ang:
        return both_scored, f"{scores_by_team[0][1]}-{scores_by_team[1][1]} (BTTS {'Yes' if both_scored else 'No'})"

    # Over / Under X.5 Goals (team-scoped if player != "Match", otherwise match total)
    m_ou = re.search(r"\b(over|under)\s+(\d+(?:\.\d+)?)\s*goal", ang)
    if m_ou:
        direction, line = m_ou.group(1), float(m_ou.group(2))
        if _norm_token(subject) != "match":
            sc_pair = _subject_score()
            if sc_pair is not None:
                hit = (sc_pair[0] > line) if direction == "over" else (sc_pair[0] < line)
                return hit, f"{sc_pair[0]} goal{'s' if sc_pair[0] != 1 else ''}"
            return None
        hit = (total_goals > line) if direction == "over" else (total_goals < line)
        return hit, f"{total_goals} total goals"

    # Team X+ Goals
    m_tg = re.search(r"(\d+)\s*\+\s*goal", ang)
    if m_tg and _norm_token(subject) != "match":
        thresh = int(m_tg.group(1))
        sc_pair = _subject_score()
        if sc_pair is not None:
            return (sc_pair[0] >= thresh), f"{sc_pair[0]} goal{'s' if sc_pair[0] != 1 else ''}"

    # Win or Draw / Double Chance
    if "win or draw" in ang or "double chance" in ang:
        sc_pair = _subject_score()
        if sc_pair is not None:
            return (sc_pair[0] >= sc_pair[1]), f"{sc_pair[0]}-{sc_pair[1]}"

    # Draw No Bet / Win (analytical result)
    if ang in ("win", "to win", "match win"):
        sc_pair = _subject_score()
        if sc_pair is not None:
            return (sc_pair[0] > sc_pair[1]), f"{sc_pair[0]}-{sc_pair[1]}"

    return None


def _evaluate_aleague_live_angle(
    m: dict | None,
    rd: dict,
    ev: dict | None,
    is_final: bool = False,
    summary: dict | None = None,
) -> tuple[str, str] | None:
    """Evaluate an A-League team/match leg live from the ESPN scoreboard event.

    Returns (new_state, stat_text) where new_state is 'hit', 'miss', or 'live',
    or None if the stat (e.g. corners/cards) is not exposed on the scoreboard.
    """
    if not isinstance(ev, dict):
        return None
    comps = ev.get("competitions") or []
    if not comps:
        return None
    competitors = comps[0].get("competitors") or []
    if len(competitors) < 2:
        return None
    scores_by_team: list[tuple[dict, int, dict]] = []
    for c in competitors:
        try:
            sc = int(float(str(c.get("score") or "0").strip()))
        except Exception:
            return None
        scores_by_team.append((c.get("team") or {}, sc, c))

    s0, s1 = scores_by_team[0][1], scores_by_team[1][1]
    total_goals = s0 + s1
    both_scored = s0 >= 1 and s1 >= 1

    st_obj = ev.get("status") or {}
    st_type = st_obj.get("type") or {}
    status_name = str(st_type.get("name") or "").upper()
    detail_low = str(st_type.get("shortDetail") or st_type.get("detail") or "").lower()
    try:
        period = int(st_obj.get("period") or 0)
    except Exception:
        period = 0
    is_ht = "HALF_TIME" in status_name or "halftime" in detail_low or detail_low.strip() == "ht"
    is_ht_or_later = is_final or is_ht or period >= 2

    ang = str(rd.get("angle") or "").strip().lower()
    subject = str(rd.get("player") or "").strip()

    # Leave corners/cards untouched if ESPN scoreboard doesn't expose them
    if any(tok in ang for tok in ("corner", "card", "booking", "yellow", "red card")):
        return None

    def _subject_score() -> tuple[int, int] | None:
        if not subject or _norm_token(subject) == "match":
            return None
        for idx_t, (tm, sc, _c) in enumerate(scores_by_team):
            if _team_matches(subject, tm):
                return sc, scores_by_team[1 - idx_t][1]
        return None

    def _h1_goals() -> int | None:
        # Gather candidate competitor arrays: scoreboard event first, then summary header
        comp_sources = [competitors]
        if isinstance(summary, dict):
            hdr_comps = (summary.get("header") or {}).get("competitions") or []
            if hdr_comps and (hdr_comps[0].get("competitors") or []):
                comp_sources.append(hdr_comps[0]["competitors"])
        for comp_list in comp_sources:
            found_ls = False
            ls_sum = 0
            for c_obj in comp_list:
                lines = c_obj.get("linescores") or []
                if not lines:
                    continue
                for idx_ls, ls in enumerate(lines):
                    p_num = ls.get("period")
                    if p_num == 1 or (p_num is None and idx_ls == 0):
                        raw_v = ls.get("value")
                        if raw_v is None or str(raw_v).strip() == "":
                            raw_v = ls.get("displayValue")
                        if raw_v is None or str(raw_v).strip() == "":
                            continue
                        try:
                            ls_sum += int(float(str(raw_v).strip()))
                            found_ls = True
                        except Exception:
                            pass
            if found_ls:
                return ls_sum
        # Fall back to total goals if still in 1H or right at HT
        if period == 1 or is_ht:
            return total_goals
        return None

    # First Half Over/Under X.5 Goals
    if any(tok in ang for tok in ("first half", "1st half", "1h")):
        m_1h = re.search(r"\b(over|under)\s+(\d+(?:\.\d+)?)\s*goal", ang)
        if not m_1h:
            return None
        direction, line = m_1h.group(1), float(m_1h.group(2))
        h1_g = _h1_goals()
        if h1_g is None:
            # If we're already past 1H and have no linescores, only mark hit if full-time total == 0 (impossible for over)
            if is_ht_or_later and total_goals == 0:
                return ("miss" if direction == "over" else "hit"), "1H: 0 goals"
            return None
        lbl = f"1H: {h1_g} goal{'s' if h1_g != 1 else ''}"
        if direction == "over":
            if h1_g > line:
                return "hit", f"Hit ({lbl})"
            return ("miss" if is_ht_or_later else "live"), lbl
        else:
            if h1_g > line:
                return "miss", lbl
            return ("hit" if is_ht_or_later else "live"), (f"Hit ({lbl})" if is_ht_or_later else lbl)

    # Both Teams to Score
    if "both teams to score" in ang or ang == "btts" or "btts yes" in ang:
        if both_scored:
            return "hit", f"Hit ({s0}-{s1})"
        if is_final:
            return "miss", f"{s0}-{s1} (No BTTS)"
        teams_scored = (1 if s0 >= 1 else 0) + (1 if s1 >= 1 else 0)
        return "live", f"{s0}-{s1} · {teams_scored} team{'s' if teams_scored != 1 else ''} scored"

    # Full-time Over / Under X.5 Goals (team-scoped if player != "Match")
    m_ou = re.search(r"\b(over|under)\s+(\d+(?:\.\d+)?)\s*goal", ang)
    if m_ou:
        direction, line = m_ou.group(1), float(m_ou.group(2))
        if _norm_token(subject) != "match":
            sc_pair = _subject_score()
            if sc_pair is None:
                return None
            actual = sc_pair[0]
        else:
            actual = total_goals
        lbl = f"{actual} goal{'s' if actual != 1 else ''}"
        if direction == "over":
            if actual > line:
                return "hit", f"Hit ({lbl})"
            return ("miss" if is_final else "live"), lbl
        else:
            if actual > line:
                return "miss", lbl
            return ("hit" if is_final else "live"), (f"Hit ({lbl})" if is_final else lbl)

    # Team X+ Goals
    m_tg = re.search(r"(\d+)\s*\+\s*goal", ang)
    if m_tg and _norm_token(subject) != "match":
        thresh = int(m_tg.group(1))
        sc_pair = _subject_score()
        if sc_pair is None:
            return None
        actual = sc_pair[0]
        lbl = f"{actual} goal{'s' if actual != 1 else ''}"
        if actual >= thresh:
            return "hit", f"Hit ({lbl})"
        return ("miss" if is_final else "live"), lbl

    # Win or Draw / Double Chance
    if "win or draw" in ang or "double chance" in ang:
        sc_pair = _subject_score()
        if sc_pair is None:
            return None
        t_sc, o_sc = sc_pair
        if is_final:
            return ("hit" if t_sc >= o_sc else "miss"), f"{t_sc}-{o_sc}"
        status_word = "Leading" if t_sc > o_sc else ("Drawn" if t_sc == o_sc else "Trailing")
        return "live", f"{status_word} {t_sc}-{o_sc}"

    # Win / Match Result
    if ang in ("win", "to win", "match win") or ang.startswith("match result"):
        sc_pair = _subject_score()
        if sc_pair is None:
            return None
        t_sc, o_sc = sc_pair
        if is_final:
            return ("hit" if t_sc > o_sc else "miss"), f"{t_sc}-{o_sc}"
        status_word = "Leading" if t_sc > o_sc else ("Drawn" if t_sc == o_sc else "Trailing")
        return "live", f"{status_word} {t_sc}-{o_sc}"

    return None


def espn_auto_settle_matches(
    existing_matches: list[dict],
    existing_results: list[dict],
    now_syd: dt.datetime,
) -> list[dict]:
    """Zero-token first pass: settle completed NBA, NFL, and A-League matches via ESPN public JSON."""
    finished_ids = {base_match_id(r.get("id")) for r in existing_results if r.get("id")}
    scoreboard_cache: dict[tuple[str, str], list[dict]] = {}
    settled: list[dict] = []

    for m in existing_matches:
        slug = m.get("slug")
        sport = str(m.get("sport") or "")
        if not slug or sport not in ESPN_SPORT_PATHS or base_match_id(slug) in finished_ids:
            continue
        if not m.get("startIso"):
            continue
        try:
            start_dt = parse_iso_timestamp(str(m["startIso"]))
        except Exception:
            continue
        if now_syd < start_dt:
            continue

        ev = _espn_find_final_event(m, scoreboard_cache)
        if not ev or not ev.get("id"):
            continue

        summary_path = f"/apis/site/v2/sports/{ESPN_SPORT_PATHS[sport]}/summary?event={ev['id']}"
        summary = fetch_espn_json(summary_path)
        if not summary:
            continue

        player_map = _extract_espn_player_stats(sport, summary)
        if not player_map:
            continue

        stages = m.get("stages") or {}
        active_stage = stages.get("confirmed") if (is_match_confirmed(m) and isinstance(stages.get("confirmed"), dict) and stages["confirmed"].get("reads")) else (stages.get("early") or {})
        reads = active_stage.get("reads") or []
        if not reads:
            continue

        legs: list[dict] = []
        all_ok = True
        active_matched = 0
        boxscore_populated = len(player_map) >= 10
        for rd in reads:
            if sport == "A-League":
                al_live = _evaluate_aleague_live_angle(m, rd, ev, is_final=True, summary=summary)
                if al_live is not None and al_live[0] in ("hit", "miss"):
                    t_hit = (al_live[0] == "hit")
                    t_stat = re.sub(r"^Hit\s*\((.*)\)$", r"\1", al_live[1]).strip()
                    active_matched += 1
                    legs.append({
                        "text": f"{rd['player']} ({rd['angle']}) — {t_stat}",
                        "hit": t_hit,
                    })
                    continue
                team_eval = _evaluate_aleague_team_angle(m, rd, ev)
                if team_eval is not None:
                    t_hit, t_stat = team_eval
                    active_matched += 1
                    legs.append({
                        "text": f"{rd['player']} ({rd['angle']}) — {t_stat}",
                        "hit": t_hit,
                    })
                    continue
                # Defense-in-depth: NEVER fall through to player "Did not play" for Match/team-level A-League angles
                rd_p_norm = _norm_token(rd.get("player", ""))
                is_team_or_match = (
                    rd_p_norm == "match"
                    or rd_p_norm == _norm_token(m.get("teamA", ""))
                    or rd_p_norm == _norm_token(m.get("teamB", ""))
                    or any(tok in str(rd.get("angle") or "").lower() for tok in ("half", "1h", "2h", "corner", "card", "over ", "under ", "btts", "both teams", "win", "double chance"))
                )
                if is_team_or_match:
                    all_ok = False
                    break
            pstats = _lookup_player_stats(rd.get("player", ""), player_map)
            if pstats is None:
                # Never falsely mark a generic "Match" or team-level angle as "Did not play"
                if _norm_token(rd.get("player", "")) in ("match", _norm_token(m.get("teamA", "")), _norm_token(m.get("teamB", ""))):
                    all_ok = False
                    break
                if boxscore_populated:
                    legs.append({
                        "text": f"{rd['player']} ({rd['angle']}) — Did not play",
                        "hit": False,
                        "void": True,
                        "voidReason": "Did not play",
                    })
                    continue
                all_ok = False
                break
            if pstats.get("did_not_play") == 1.0 or ("min" in pstats and float(pstats.get("min", 1.0)) == 0.0):
                legs.append({
                    "text": f"{rd['player']} ({rd['angle']}) — Did not play",
                    "hit": False,
                    "void": True,
                    "voidReason": "Did not play",
                })
                continue
            eval_res = _evaluate_player_angle(sport, rd.get("angle", ""), pstats)
            if eval_res is None:
                all_ok = False
                break
            hit, stat_txt = eval_res
            active_matched += 1
            legs.append({
                "text": f"{rd['player']} ({rd['angle']}) — {stat_txt}",
                "hit": hit,
            })

        # Safety guard: require at least 1 active player stat match, unless the boxscore is populated
        # (>= 10 players, teams already verified by _espn_find_final_event) and every leg is a confirmed DNP/void.
        all_void_confirmed = boxscore_populated and all(bool(l.get("void")) for l in legs)
        if not all_ok or not legs or (active_matched == 0 and not all_void_confirmed):
            print(
                f"ESPN auto-settle skipped '{slug}': not all legs matched reliably; leaving for Gemini.",
                flush=True,
            )
            continue

        hits, leg_count, void_count = compute_result_tally({"legs": legs})
        if leg_count == 0:
            outcome = "Void"
        else:
            short = leg_count - hits
            if short == 0:
                outcome = "Hit"
            elif short == 1:
                outcome = "1 Leg Short"
            else:
                outcome = f"{short} Legs Short"

        score_line = _format_score_line(ev)
        note_prefix = f"{score_line} — " if score_line else ""
        void_txt = f" ({void_count} Void)" if void_count > 0 else ""
        if leg_count == 0:
            note_body = f"All {void_count} leg(s) voided."
        elif hits == leg_count:
            note_body = f"All {leg_count} active legs hit cleanly{void_txt}."
        else:
            note_body = f"{hits}/{leg_count} legs hit{void_txt} ({outcome})."
        result_obj = {
            "id": slug,
            "startIso": m["startIso"],
            "league": sport,
            "match": f"{m.get('teamA', '')} vs {m.get('teamB', '')}".strip(),
            "venue": str(m.get("venue") or ""),
            "hits": hits,
            "legCount": leg_count,
            "outcome": outcome,
            "note": f"{note_prefix}{note_body}",
            "legs": legs,
        }
        try:
            normalize_result(result_obj)
            validate_result_item(result_obj, f"espn[{slug}]")
            check_compliance(result_obj)
        except Exception as exc:
            print(f"ESPN auto-settle rejected '{slug}' validation: {exc}", flush=True)
            continue

        settled.append(result_obj)
        finished_ids.add(base_match_id(slug))

    return settled






# =====================================================================
# Zero-token Live Stats Fetcher (NBA, NFL, A-League, BBL/WBBL, NRL, AFL)
# =====================================================================
ESPN_LIVE_PATHS: dict[str, str] = {
    "NBA": "basketball/nba",
    "NFL": "football/nfl",
    "A-League": "soccer/aus.1",
    "BBL": "cricket/8044",
    "WBBL": "cricket/8046",
    "NRL": "rugby-league/3",
    "AFL": "australian-football/afl",
}


def _espn_find_live_or_post_event(
    m: dict,
    scoreboard_cache: dict[tuple[str, str], list[dict]],
) -> dict | None:
    sport = str(m.get("sport") or "").strip()
    path = ESPN_LIVE_PATHS.get(sport)
    if not path:
        return None
    start_iso = str(m.get("startIso") or "").strip()
    date_keys: list[str] = []
    if start_iso:
        try:
            d_utc = parse_iso_timestamp(start_iso).astimezone(dt.timezone.utc)
            date_keys = [
                d_utc.strftime("%Y%m%d"),
                (d_utc - dt.timedelta(days=1)).strftime("%Y%m%d"),
                (d_utc + dt.timedelta(days=1)).strftime("%Y%m%d"),
            ]
        except Exception:
            pass
    if not date_keys:
        date_keys = [""]

    team_a = str(m.get("teamA") or "")
    team_b = str(m.get("teamB") or "")
    for dk in date_keys:
        cache_key = (sport, dk)
        if cache_key not in scoreboard_cache:
            qs = f"?dates={dk}" if dk else ""
            sb = fetch_espn_json(f"/apis/site/v2/sports/{path}/scoreboard{qs}", timeout=12)
            scoreboard_cache[cache_key] = (sb or {}).get("events") or []
        for ev in scoreboard_cache[cache_key]:
            st_type = ((ev.get("status") or {}).get("type") or {})
            state = str(st_type.get("state") or "").lower()
            if state not in ("in", "post"):
                continue
            comps = ev.get("competitions") or []
            if not comps:
                continue
            competitors = comps[0].get("competitors") or []
            if len(competitors) < 2:
                continue
            t0 = competitors[0].get("team") or {}
            t1 = competitors[1].get("team") or {}
            if (_team_matches(team_a, t0) and _team_matches(team_b, t1)) or (_team_matches(team_a, t1) and _team_matches(team_b, t0)):
                return ev
    return None


def _format_live_note_from_event(sport: str, ev: dict) -> str:
    comps = ev.get("competitions") or []
    parts: list[str] = []
    if comps:
        for c in (comps[0].get("competitors") or []):
            abbr = ((c.get("team") or {}).get("abbreviation") or "").strip()
            score = str(c.get("score") or "").strip()
            if abbr and score:
                parts.append(f"{abbr} {score}")
    score_str = " · ".join(parts) if sport in ("BBL", "WBBL") else " - ".join(parts)
    st_type = ((ev.get("status") or {}).get("type") or {})
    detail = str(st_type.get("shortDetail") or st_type.get("description") or "").strip()
    if sport in ("BBL", "WBBL"):
        # Cricket competitor scores usually already include overs/target
        if score_str:
            return score_str if (not detail or detail.lower() == "live") else f"{score_str} · {detail}"
        return detail
    if score_str and detail:
        return f"{score_str} · {detail}"
    return score_str or detail


def _extract_generic_live_stats(sport: str, summary: dict) -> dict[str, dict[str, float]]:
    """Best-effort live player stats extractor for Cricket, NRL, and AFL."""
    if sport in ("NBA", "NFL", "A-League"):
        return _extract_espn_player_stats(sport, summary)
    out: dict[str, dict[str, float]] = {}
    if not isinstance(summary, dict):
        return out
    try:
        # 1. Cricket rosters/linescores (ESPN summary)
        if sport in ("BBL", "WBBL"):
            for grp in (summary.get("rosters") or []):
                for p in (grp.get("roster") or []):
                    ath = p.get("athlete") or {}
                    name = _norm_token(ath.get("displayName") or ath.get("shortName") or "")
                    if not name:
                        continue
                    stats_map = out.setdefault(name, {})
                    for ls in (p.get("linescores") or []):
                        s_obj = ls.get("statistics") or {}
                        cats = s_obj.get("categories") or []
                        for cat in cats:
                            cname = str(cat.get("name") or "").lower()
                            for st in (cat.get("stats") or []):
                                lbl = str(st.get("name") or st.get("abbreviation") or "").lower()
                                val_raw = st.get("value")
                                try:
                                    val = float(val_raw)
                                except Exception:
                                    continue
                                if "bat" in cname or lbl in ("r", "runs", "4s", "6s", "b", "balls"):
                                    if lbl in ("r", "runs"):
                                        stats_map["runs"] = max(stats_map.get("runs", 0.0), val)
                                    elif lbl == "4s":
                                        stats_map["fours"] = max(stats_map.get("fours", 0.0), val)
                                    elif lbl == "6s":
                                        stats_map["sixes"] = max(stats_map.get("sixes", 0.0), val)
                                    elif lbl in ("b", "balls"):
                                        stats_map["balls"] = max(stats_map.get("balls", 0.0), val)
                                if "bowl" in cname or lbl in ("w", "wkts", "wickets"):
                                    if lbl in ("w", "wkts", "wickets"):
                                        stats_map["wickets"] = max(stats_map.get("wickets", 0.0), val)
        # 2. NRL / AFL boxscore players if exposed
        elif sport in ("NRL", "AFL"):
            box = summary.get("boxscore") or {}
            for team_blk in (box.get("players") or []):
                for cat in (team_blk.get("statistics") or []):
                    labels = [str(l or "").lower() for l in (cat.get("labels") or [])]
                    for ath_entry in (cat.get("athletes") or []):
                        ath = ath_entry.get("athlete") or {}
                        name = _norm_token(ath.get("displayName") or ath.get("shortName") or "")
                        if not name:
                            continue
                        vals = ath_entry.get("stats") or []
                        stats_map = out.setdefault(name, {})
                        for lbl, vraw in zip(labels, vals):
                            try:
                                val = float(vraw)
                            except Exception:
                                continue
                            if sport == "NRL":
                                if lbl in ("t", "tr", "tries"):
                                    stats_map["tries"] = val
                                elif lbl in ("tkl", "tackles"):
                                    stats_map["tackles"] = val
                                elif lbl in ("m", "mg", "metres", "runmetres"):
                                    stats_map["metres"] = val
                            elif sport == "AFL":
                                if lbl in ("d", "disp", "disposals"):
                                    stats_map["disposals"] = val
                                elif lbl in ("g", "goals"):
                                    stats_map["goals"] = val
                                elif lbl in ("m", "marks"):
                                    stats_map["marks"] = val
                                elif lbl in ("t", "tkl", "tackles"):
                                    stats_map["tackles"] = val
    except Exception:
        return out
    return out


def _eval_live_leg_stat(sport: str, player_name: str, angle: str, player_map: dict[str, dict[str, float]]) -> tuple[bool, str] | None:
    """Evaluate a single leg against live player stats; returns (is_hit, stat_text) or None."""
    if not player_map or not player_name or not angle:
        return None
    if sport in ("NBA", "NFL", "A-League"):
        pstats = _lookup_player_stats(player_name, player_map)
        if not pstats:
            return None
        return _evaluate_player_angle(sport, angle, pstats)

    pstats = _lookup_player_stats(player_name, player_map)
    if not pstats:
        return None
    ang = angle.strip().lower()
    m_plus = re.search(r"(\d+(?:\.\d+)?)\s*\+", ang)
    if not m_plus:
        return None
    threshold = float(m_plus.group(1))
    stat_key = None
    unit = ""
    if sport in ("BBL", "WBBL"):
        if "run" in ang:
            stat_key, unit = "runs", "runs"
        elif "wicket" in ang or "wkt" in ang:
            stat_key, unit = "wickets", "wkt"
        elif "six" in ang:
            stat_key, unit = "sixes", "sixes"
        elif "four" in ang:
            stat_key, unit = "fours", "fours"
    elif sport == "NRL":
        if "try" in ang or "tries" in ang:
            stat_key, unit = "tries", "tries"
        elif "tackle" in ang:
            stat_key, unit = "tackles", "tkl"
        elif "metre" in ang or "meter" in ang:
            stat_key, unit = "metres", "m"
    elif sport == "AFL":
        if "disposal" in ang:
            stat_key, unit = "disposals", "disp"
        elif "goal" in ang:
            stat_key, unit = "goals", "goals"
        elif "mark" in ang:
            stat_key, unit = "marks", "marks"
        elif "tackle" in ang:
            stat_key, unit = "tackles", "tkl"

    if not stat_key or stat_key not in pstats:
        return None
    actual = pstats[stat_key]
    disp = str(int(actual)) if actual == int(actual) else f"{actual:.1f}"
    return (actual >= threshold), f"{disp} {unit}"


def _update_legs_nondestructively(
    sport: str,
    legs: list[dict],
    player_map: dict[str, dict[str, float]],
    is_editor: bool = False,
    is_final: bool = False,
    match_obj: dict | None = None,
    ev: dict | None = None,
    summary: dict | None = None,
) -> int:
    """Update liveStat/liveState without ever downgrading manual hit/miss/void or wiping manual notes."""
    updates = 0
    for leg in legs:
        if not isinstance(leg, dict):
            continue
        cur_state = str(leg.get("liveState") or "").strip().lower()
        locked_manual = cur_state in ("hit", "miss", "void")
        if is_editor:
            raw_text = str(leg.get("text") or "").strip()
            parts = re.split(r"\s+[—–-]\s+", raw_text, maxsplit=1)
            pname = re.sub(r"\s*\([^)]*\)\s*$", "", parts[0]).strip() if parts else ""
            ang = parts[1].strip() if len(parts) > 1 else ""
        else:
            pname = str(leg.get("player") or "").strip()
            ang = str(leg.get("angle") or "").strip()

        if sport == "A-League" and ev is not None:
            al_live = _evaluate_aleague_live_angle(match_obj, {"player": pname, "angle": ang}, ev, is_final=is_final, summary=summary)
            if al_live is not None:
                al_state, al_stat = al_live
                if leg.get("liveStat") != al_stat:
                    leg["liveStat"] = al_stat
                    updates += 1
                if not locked_manual and cur_state != al_state:
                    leg["liveState"] = al_state
                    updates += 1
                continue

        eval_res = _eval_live_leg_stat(sport, pname, ang, player_map)
        if not eval_res:
            continue
        is_hit, stat_text = eval_res
        if leg.get("liveStat") != stat_text:
            leg["liveStat"] = stat_text
            updates += 1
        if not locked_manual:
            new_state = "hit" if is_hit else ("miss" if is_final else "live")
            if cur_state != new_state:
                leg["liveState"] = new_state
                updates += 1
    return updates




def _parse_ep_leg_parts(raw_text: str) -> tuple[str, str]:
    """Extract (player_name, angle) from an Editor's Pick leg text."""
    txt = str(raw_text or "").strip()
    parts = re.split(r"\s+[—–-]\s+", txt, maxsplit=1)
    pname = re.sub(r"\s*\([^)]*\)\s*$", "", parts[0]).strip() if parts else ""
    ang = parts[1].strip() if len(parts) > 1 else ""
    return pname, ang


def _split_match_teams(match_str: str) -> tuple[str, str] | None:
    parts = re.split(r"\s+vs\s+", str(match_str or ""), maxsplit=1, flags=re.I)
    if len(parts) != 2:
        return None
    ta, tb = parts[0].strip(), parts[1].strip()
    return (ta, tb) if (ta and tb) else None


def _get_cached_espn_fixture(
    sport: str,
    match_str: str,
    start_iso: str | None,
    scoreboard_cache: dict[tuple[str, str], list[dict]],
    fixture_cache: dict[tuple[str, str], dict | None],
) -> dict | None:
    """Fetch & cache ESPN event + summary + player_map once per (sport, match)."""
    if sport not in ESPN_LIVE_PATHS:
        return None
    key = (sport, _norm_token(match_str))
    if key in fixture_cache:
        return fixture_cache[key]
    teams = _split_match_teams(match_str)
    if not teams:
        fixture_cache[key] = None
        return None
    pseudo_match = {
        "sport": sport,
        "teamA": teams[0],
        "teamB": teams[1],
        "startIso": start_iso,
    }
    ev = _espn_find_live_or_post_event(pseudo_match, scoreboard_cache)
    if not ev:
        fixture_cache[key] = None
        return None
    ev_state = str(((ev.get("status") or {}).get("type") or {}).get("state") or "").lower()
    is_final = ev_state == "post"
    ev_id = str(ev.get("id") or "").strip()
    summary = None
    player_map: dict[str, dict[str, float]] = {}
    if ev_id:
        summary = fetch_espn_json(
            f"/apis/site/v2/sports/{ESPN_LIVE_PATHS[sport]}/summary?event={ev_id}",
            timeout=12,
        )
        if summary:
            player_map = _extract_generic_live_stats(sport, summary)
    entry = {
        "sport": sport,
        "match": match_str,
        "teamA": teams[0],
        "teamB": teams[1],
        "ev": ev,
        "ev_state": ev_state,
        "is_final": is_final,
        "summary": summary,
        "player_map": player_map,
        "live_note": _format_live_note_from_event(sport, ev),
    }
    fixture_cache[key] = entry
    return entry


def espn_auto_settle_editor_picks(
    editor_picks: list[dict],
    now_syd: dt.datetime,
    fixture_cache: dict[tuple[str, str], dict | None] | None = None,
) -> tuple[list[dict], int]:
    """Zero-token settlement pass for pending editorPicks (single-match AND combined cross-match).

    - Reuses ESPN fixture lookups via fixture_cache so each fixture is fetched once per run.
    - For combined picks: keeps outcome == 'Pending' until ALL referenced fixtures are final
      (state == 'post') and every leg resolves cleanly. Never voids unstarted fixture legs.
    - Never modifies already-settled editorPicks.
    """
    if not isinstance(editor_picks, list) or not editor_picks:
        return copy.deepcopy(editor_picks or []), 0

    out = copy.deepcopy(editor_picks)
    scoreboard_cache: dict[tuple[str, str], list[dict]] = {}
    f_cache: dict[tuple[str, str], dict | None] = fixture_cache if fixture_cache is not None else {}
    settled_count = 0

    for ep in out:
        if not isinstance(ep, dict) or str(ep.get("outcome") or "") != "Pending":
            continue
        orig_legs = ep.get("legs") or []
        if not orig_legs:
            continue
        ep_league = str(ep.get("league") or "").strip()
        ep_match = str(ep.get("match") or "").strip()

        is_combined = any(isinstance(l, dict) and l.get("sport") and l.get("match") for l in orig_legs) or ep_league in ("Combined", "Cross-Match")
        if not is_combined and ep_league not in ESPN_LIVE_PATHS:
            continue

        all_final = True
        all_ok = True
        settled_legs: list[dict] = []
        note_parts: list[str] = []
        seen_notes: set[str] = set()

        for leg in orig_legs:
            if not isinstance(leg, dict):
                all_ok = False
                break
            leg_sport = str(leg.get("sport") or ep_league).strip()
            leg_match = str(leg.get("match") or ep_match).strip()
            fx = _get_cached_espn_fixture(leg_sport, leg_match, ep.get("startIso"), scoreboard_cache, f_cache)
            if not fx:
                all_final = False
                all_ok = False
                break
            if fx.get("live_note") and fx["live_note"] not in seen_notes:
                seen_notes.add(fx["live_note"])
                note_parts.append(f"{leg_sport}: {fx['live_note']}" if is_combined else fx["live_note"])
            if not fx.get("is_final"):
                all_final = False
                break

            pname, ang = _parse_ep_leg_parts(leg.get("text") or "")
            if not pname or not ang:
                all_ok = False
                break

            eval_res: tuple[bool, str] | None = None
            if leg_sport == "A-League":
                al_live = _evaluate_aleague_live_angle(
                    {"teamA": fx["teamA"], "teamB": fx["teamB"]},
                    {"player": pname, "angle": ang},
                    fx["ev"],
                    is_final=True,
                    summary=fx["summary"],
                )
                if al_live is not None and al_live[0] in ("hit", "miss"):
                    t_hit = (al_live[0] == "hit")
                    t_stat = re.sub(r"^Hit\s*\((.*)\)$", r"\1", al_live[1]).strip()
                    eval_res = (t_hit, t_stat)
            if eval_res is None:
                eval_res = _eval_live_leg_stat(leg_sport, pname, ang, fx["player_map"])
            if eval_res is None:
                all_ok = False
                break
            is_hit, stat_txt = eval_res
            base_txt = str(leg.get("text") or "").strip()
            new_leg = {
                "text": f"{base_txt} ({stat_txt})",
                "hit": bool(is_hit),
            }
            if leg.get("sport"):
                new_leg["sport"] = leg["sport"]
            if leg.get("match"):
                new_leg["match"] = leg["match"]
            settled_legs.append(new_leg)

        if not all_final or not all_ok or len(settled_legs) != len(orig_legs):
            continue

        active_legs = [l for l in settled_legs if not l.get("void")]
        hits = sum(1 for l in active_legs if l.get("hit") is True)
        active_total = len(active_legs)
        outcome = "Void" if active_total == 0 else ("Hit" if hits == active_total else "Miss")
        ep["legs"] = settled_legs
        ep["hits"] = hits
        ep["legCount"] = active_total
        ep["outcome"] = outcome
        ep["liveUpdates"] = False
        ep["liveNote"] = " · ".join(note_parts) if note_parts else ""
        ep["liveUpdatedAt"] = now_syd.isoformat()
        settled_count += 1
        print(f"ESPN auto-settled Editor's Pick '{ep.get('id')}': {outcome} ({hits}/{active_total})", flush=True)

    return out, settled_count


def merge_editor_picks(existing_eps: list[dict], incoming_settled: list[dict] | None) -> list[dict]:
    """Merge Gemini-settled Editor's Picks strictly into Pending items only; never alter settled picks."""
    out = copy.deepcopy(existing_eps or [])
    if not isinstance(incoming_settled, list) or not incoming_settled:
        return out
    by_id = {str(ep.get("id") or ""): ep for ep in out if isinstance(ep, dict) and ep.get("id")}
    for inc in incoming_settled:
        if not isinstance(inc, dict):
            continue
        ep_id = str(inc.get("id") or "").strip()
        target = by_id.get(ep_id)
        if not target or str(target.get("outcome") or "") != "Pending":
            continue
        legs = inc.get("legs")
        if not isinstance(legs, list) or not legs:
            continue
        outcome = str(inc.get("outcome") or "").strip()
        if outcome not in ("Hit", "Miss", "Void"):
            continue
        cleaned_legs = []
        for l in legs:
            if not isinstance(l, dict) or not str(l.get("text") or "").strip():
                cleaned_legs = []
                break
            entry = {"text": str(l["text"]).strip(), "hit": bool(l.get("hit"))}
            if l.get("void"):
                entry["void"] = True
                entry["voidReason"] = str(l.get("voidReason") or "Did not play").strip()
            cleaned_legs.append(entry)
        if not cleaned_legs:
            continue
        active_legs = [l for l in cleaned_legs if not l.get("void")]
        hits = sum(1 for l in active_legs if l.get("hit") is True)
        target["legs"] = cleaned_legs
        target["hits"] = hits
        target["legCount"] = len(active_legs)
        target["outcome"] = "Void" if not active_legs else ("Hit" if hits == len(active_legs) else "Miss")
        target["liveUpdates"] = False
        print(f"Merged settled Editor's Pick '{ep_id}': {target['outcome']} ({hits}/{len(active_legs)})", flush=True)
    return out


def run_live_stats_update(
    existing: dict,
    now_syd: dt.datetime,
    target_slug: str = "",
) -> tuple[dict, int, list[str]]:
    """Zero-token live score & player stat refresh across NBA, NFL, A-League, BBL/WBBL, NRL, AFL."""
    candidate = copy.deepcopy(existing)
    matches = candidate.get("matches") or []
    editor_picks = candidate.get("editorPicks") or []
    scoreboard_cache: dict[tuple[str, str], list[dict]] = {}
    now_iso = now_syd.isoformat()
    touched = 0
    notes: list[str] = []

    target_base = base_match_id(target_slug) if target_slug else ""
    finished_ids = {base_match_id(r.get("id")) for r in (candidate.get("results") or []) if isinstance(r, dict) and r.get("id")}

    for m in matches:
        slug = str(m.get("slug") or "")
        if target_slug and slug != target_slug and base_match_id(slug) != target_base:
            continue
        if base_match_id(slug) in finished_ids:
            if target_slug:
                notes.append(f"{slug}: already settled in results — skipping live stats.")
            continue
        sport = str(m.get("sport") or "").strip()
        if sport not in ESPN_LIVE_PATHS:
            if target_slug:
                notes.append(f"{slug}: sport '{sport}' has no configured live feed.")
            continue
        ev = _espn_find_live_or_post_event(m, scoreboard_cache)
        if not ev:
            if target_slug:
                notes.append(f"{slug}: no live/in-progress ESPN event found yet.")
            continue
        ev_state = str(((ev.get("status") or {}).get("type") or {}).get("state") or "").lower()
        is_final = ev_state == "post"
        live_note = _format_live_note_from_event(sport, ev)
        if live_note:
            m["liveUpdates"] = not is_final
            m["liveNote"] = live_note
            m["liveUpdatedAt"] = now_iso
            touched += 1

        player_map: dict[str, dict[str, float]] = {}
        summary: dict | None = None
        ev_id = str(ev.get("id") or "").strip()
        if ev_id:
            summary = fetch_espn_json(
                f"/apis/site/v2/sports/{ESPN_LIVE_PATHS[sport]}/summary?event={ev_id}",
                timeout=12,
            )
            if summary:
                player_map = _extract_generic_live_stats(sport, summary)

        stages = m.get("stages") or {}
        st_key = str(m.get("defaultStage") or "early").strip().lower()
        active_st = stages.get(st_key) or stages.get("confirmed") or stages.get("early")
        leg_updates = 0
        if isinstance(active_st, dict) and isinstance(active_st.get("reads"), list):
            leg_updates = _update_legs_nondestructively(sport, active_st["reads"], player_map, is_editor=False, is_final=is_final, match_obj=m, ev=ev, summary=summary)

        # Also update any matching pending Editor's Pick for the same fixture
        team_a = _norm_token(str(m.get("teamA") or ""))
        team_b = _norm_token(str(m.get("teamB") or ""))
        for ep in editor_picks:
            if str(ep.get("outcome") or "") != "Pending":
                continue
            ep_match = _norm_token(str(ep.get("match") or ""))
            if team_a and team_b and team_a in ep_match and team_b in ep_match:
                if live_note:
                    ep["liveUpdates"] = not is_final
                    ep["liveNote"] = live_note
                    ep["liveUpdatedAt"] = now_iso
                ep_legs = ep.get("legs") or []
                leg_updates += _update_legs_nondestructively(sport, ep_legs, player_map, is_editor=True, is_final=is_final, match_obj=m, ev=ev, summary=summary)

        notes.append(f"{slug}: '{live_note or 'live'}' (leg updates={leg_updates}, players_found={len(player_map)})")

    # Update any pending combined/cross-match Editor's Picks using shared fixture cache
    fixture_cache: dict[tuple[str, str], dict | None] = {}
    for m in matches:
        m_sport = str(m.get("sport") or "").strip()
        m_name = f"{m.get('teamA', '')} vs {m.get('teamB', '')}".strip()
        if m_sport in ESPN_LIVE_PATHS and m_name:
            ev = _espn_find_live_or_post_event(m, scoreboard_cache)
            if ev:
                ev_state = str(((ev.get("status") or {}).get("type") or {}).get("state") or "").lower()
                ev_id = str(ev.get("id") or "").strip()
                summ = None
                pmap: dict[str, dict[str, float]] = {}
                if ev_id:
                    summ = fetch_espn_json(
                        f"/apis/site/v2/sports/{ESPN_LIVE_PATHS[m_sport]}/summary?event={ev_id}",
                        timeout=12,
                    )
                    if summ:
                        pmap = _extract_generic_live_stats(m_sport, summ)
                fixture_cache[(m_sport, _norm_token(m_name))] = {
                    "sport": m_sport,
                    "match": m_name,
                    "teamA": str(m.get("teamA") or ""),
                    "teamB": str(m.get("teamB") or ""),
                    "ev": ev,
                    "ev_state": ev_state,
                    "is_final": (ev_state == "post"),
                    "summary": summ,
                    "player_map": pmap,
                    "live_note": _format_live_note_from_event(m_sport, ev),
                }

    for ep in editor_picks:
        if str(ep.get("outcome") or "") != "Pending":
            continue
        ep_legs = ep.get("legs") or []
        is_combined = any(isinstance(l, dict) and l.get("sport") and l.get("match") for l in ep_legs) or str(ep.get("league") or "") in ("Combined", "Cross-Match")
        if not is_combined:
            continue
        any_live = False
        any_not_final = False
        ep_notes: list[str] = []
        seen_ep_notes: set[str] = set()
        ep_leg_updates = 0
        for leg in ep_legs:
            if not isinstance(leg, dict):
                continue
            lsport = str(leg.get("sport") or "").strip()
            lmatch = str(leg.get("match") or "").strip()
            if not lsport or not lmatch:
                continue
            fx = _get_cached_espn_fixture(lsport, lmatch, ep.get("startIso"), scoreboard_cache, fixture_cache)
            if not fx:
                any_not_final = True
                continue
            any_live = True
            if not fx["is_final"]:
                any_not_final = True
            if fx["live_note"] and fx["live_note"] not in seen_ep_notes:
                seen_ep_notes.add(fx["live_note"])
                ep_notes.append(f"{lsport}: {fx['live_note']}")
            ep_leg_updates += _update_legs_nondestructively(
                lsport, [leg], fx["player_map"], is_editor=True, is_final=fx["is_final"],
                match_obj={"teamA": fx["teamA"], "teamB": fx["teamB"]}, ev=fx["ev"], summary=fx["summary"],
            )
        if any_live:
            ep["liveUpdates"] = any_not_final
            if ep_notes:
                ep["liveNote"] = " · ".join(ep_notes)
            ep["liveUpdatedAt"] = now_iso
            touched += 1
            notes.append(f"{ep.get('id')}: combined Editor's Pick updated ({ep_leg_updates} leg updates)")

    return candidate, touched, notes


def build_single_match_prompt(now_syd: dt.datetime, target_match: dict, lineup_hint: str = "") -> str:
    """Build a lean single-match confirmation/refresh prompt (never regenerates both stages)."""
    sport = str(target_match.get("sport") or "").strip()
    team_a = str(target_match.get("teamA") or "").strip()
    team_b = str(target_match.get("teamB") or "").strip()
    slug = str(target_match.get("slug") or "").strip()
    venue = str(target_match.get("venue") or "").strip()
    start_iso = str(target_match.get("startIso") or "").strip()
    stages = target_match.get("stages") or {}
    cur_key = str(target_match.get("defaultStage") or "early").strip().lower()
    cur_stage = stages.get(cur_key) or stages.get("confirmed") or stages.get("early") or {}
    cur_reads_json = json.dumps(cur_stage.get("reads") or [], ensure_ascii=False)
    cur_script = str(cur_stage.get("script") or "").strip()
    cur_conds = json.dumps(cur_stage.get("conditions") or [], ensure_ascii=False)

    if sport in ("BBL", "WBBL"):
        sources_hint = "Search cricket.com.au, bigbash.com.au, and espncricinfo.com for the latest bat flip result, confirmed playing XI, and batting order."
        confirm_label = "Post-toss confirmed: no changes, read stands."
    elif sport == "A-League":
        sources_hint = "Search official club/A-League sources and ESPN for confirmed starting XIs and late absences."
        confirm_label = "Starting XIs confirmed: no changes, read stands."
    elif sport in ("NBA", "NFL"):
        sources_hint = "Search ESPN and official team injury reports for confirmed starters, inactives, and current 2026–27 team rosters (verify no traded/retired/injured players remain in the read)."
        confirm_label = "Lineups confirmed: no changes, read stands."
    else:
        sources_hint = "Search official league sources and ESPN for confirmed lineups, team news, and late changes."
        confirm_label = "Lineups confirmed: no changes, read stands."

    hint_block = ""
    if lineup_hint and lineup_hint.strip():
        hint_block = (
            f"\nUSER-PROVIDED CONFIRMED LINEUP / BATTING ORDER (treat verbatim as authoritative):\n"
            f"{lineup_hint.strip()}\n"
        )

    return f"""You are updating ONE single GameScript match preview right now ({now_syd.strftime('%a %-d %b %Y, %-I:%M %p %Z')}).

MATCH: {team_a} vs {team_b} ({sport}, slug: "{slug}")
START: {start_iso} | VENUE: {venue}
CURRENT SCRIPT: {cur_script}
CURRENT CONDITIONS: {cur_conds}
CURRENT READS: {cur_reads_json}

LIVE VERIFICATION:
{sources_hint}{hint_block}
STRICT RULES:
1. Update ONLY this one match. Do NOT output duplicate pre-toss and post-toss stages.
2. Zero gambling, betting, wagering, bookmaker, odds, stake, payout, multi, SGM, parlay, TAB, bonus, promo, or "no ads" terms anywhere. Use factual sports stats wording only.
3. For BBL/WBBL, NEVER use team totals, match sixes/fours totals, or phase/powerplay totals.
4. For A-League, use 3 distinct, non-redundant, high-probability TEAM/MATCH angles ONLY (NO player props, NO longshots/exact scores). Set "player" to "Match" or the exact team name. STRICT NON-REDUNDANCY: Never stack overlapping legs (no Team Win + Over 2.5 Goals + Team Over 1.5 Goals; no Match Over 2.5 + Team Over 1.5; no Over 1.5 + Over 2.5; no Team 1+ Goal + BTTS or Team Over 1.5). At most ONE full-time scoring angle per match. Pick 1 from each category: (1) Result ("Win" or "Win or Draw"); (2) ONE full-time scoring angle ("Over 1.5 Goals", "Over 2.5 Goals", team "Over 1.5 Goals", or "Both Teams to Score"); (3) ONE independent angle ("First Half Over 0.5 Goals", "Match 8+ Corners" / team "4+ Corners", or "Match 3+ Cards" / team "1+ Card"). Keep clean ".5" phrasing.
5. If NO legs, picks, or batting-order angle actually need to change, return the LEAN unchanged response:
   {{"changed": false, "confirmationNote": "{confirm_label}"}}
6. Only if a leg/pick or batting-order angle ACTUALLY changed due to toss/XI/injury/lineup news, return:
   {{
     "changed": true,
     "confirmationNote": "Short 1-line confirmation note",
     "whatChanged": "One punchy sentence explaining exactly what changed (no prefix like 'What changed:').",
     "anglePreview": "Short 3-6 word angle preview",
     "script": "Updated concise 1-2 sentence match script",
     "conditions": [{{"label": "...", "value": "..."}}],
     "reads": [{{"player": "...", "team": "...", "angle": "...", "rationale": "...", "form": "Last 5: ... (verified stat, or empty string if unavailable)"}}]
   }}
Output ONLY valid JSON with no markdown fences or extra prose."""


def _is_recently_manually_updated(
    m: dict,
    now_syd: dt.datetime,
    window_minutes: int = 90,
) -> str | None:
    """Return a skip reason if an upcoming match was manually updated recently or post-toss verified.

    Finished/past-kickoff matches return None so scheduled settlement still runs normally.
    """
    if not isinstance(m, dict):
        return None
    start_dt = parse_iso_timestamp(str(m.get("startIso") or ""))
    # Only skip pre-match refreshes; once past kickoff (or > 0h past start), never block settlement
    if start_dt is not None and start_dt <= now_syd:
        return None
    manual_raw = str(m.get("manualUpdateAt") or "").strip()
    if manual_raw:
        manual_dt = parse_iso_timestamp(manual_raw)
        if manual_dt is not None:
            age_secs = (now_syd - manual_dt).total_seconds()
            if 0 <= age_secs <= window_minutes * 60:
                local_lbl = manual_dt.astimezone(SYDNEY_TZ).strftime("%-I:%M %p %Z").replace("AM", "am").replace("PM", "pm")
                return f"manually updated at {local_lbl}"
    if m.get("postTossVerified") is True and start_dt is not None and start_dt > now_syd:
        return "already post-toss verified pre-match"
    return None


def apply_single_match_update(
    existing: dict,
    target_match: dict,
    delta: dict,
    now_syd: dt.datetime,
) -> dict:
    """Merge a lean single-match Gemini JSON delta while preserving all other matches, results, Editor's Picks, and live fields."""
    if not isinstance(delta, dict):
        raise ValueError("Single-match output must be a JSON object.")

    slug = str(target_match.get("slug") or "")
    changed = bool(delta.get("changed"))
    updated = copy.deepcopy(target_match)
    updated["defaultStage"] = "confirmed"
    updated["statusGroup"] = "confirmed"

    syd_stamp = now_syd.strftime("Updated %-I:%M %p %Z").replace("AM", "am").replace("PM", "pm")
    updated["updatedAt"] = syd_stamp
    updated["manualUpdateAt"] = now_syd.isoformat()
    updated["postTossVerified"] = True
    conf_note = str(delta.get("confirmationNote") or "").strip()

    stages = copy.deepcopy(updated.get("stages") or {})
    prev_stage = stages.get("confirmed") or stages.get("early") or {}

    if not changed:
        # Lean no-change flip: keep existing reads/script verbatim and hide "What changed" box
        updated.pop("whatChanged", None)
        if conf_note:
            updated["confirmationNote"] = conf_note
        elif not updated.get("confirmationNote"):
            updated["confirmationNote"] = (
                "Post-toss confirmed: no changes, read stands."
                if str(updated.get("sport") or "") in ("BBL", "WBBL")
                else "Lineups confirmed: no changes, read stands."
            )
    else:
        reads = delta.get("reads")
        if not isinstance(reads, list) or not reads:
            raise ValueError("Single-match update flagged changed=true but returned empty 'reads'.")
        # Preserve per-leg liveStat / liveState on matching players/angles
        prev_reads = prev_stage.get("reads") or []
        prev_by_key = {
            (str(r.get("player") or "").strip().lower(), str(r.get("angle") or "").strip().lower()): r
            for r in prev_reads if isinstance(r, dict)
        }
        clean_reads = []
        for ri, r_inc in enumerate(reads):
            if not isinstance(r_inc, dict):
                raise ValueError(f"Invalid read item in single-match update: {r_inc!r}")
            r_new = copy.deepcopy(r_inc)
            r_prev = prev_by_key.get((str(r_new.get("player") or "").strip().lower(), str(r_new.get("angle") or "").strip().lower()))
            if r_prev is None and ri < len(prev_reads) and isinstance(prev_reads[ri], dict):
                r_prev = prev_reads[ri]
            if r_prev:
                for lrk in ("liveStat", "liveState"):
                    if lrk in r_prev and lrk not in r_new:
                        r_new[lrk] = r_prev[lrk]
            clean_reads.append(r_new)

        new_stage = {
            "badgeText": "Post-Toss" if str(updated.get("sport") or "") in ("BBL", "WBBL") else "Confirmed",
            "updated": syd_stamp,
            "script": str(delta.get("script") or prev_stage.get("script") or "").strip(),
            "conditions": delta.get("conditions") if isinstance(delta.get("conditions"), list) else (prev_stage.get("conditions") or []),
            "reads": clean_reads,
        }
        validate_stage(new_stage, f"singleMatch[{slug}]", str(updated.get("sport") or ""))
        stages["confirmed"] = new_stage
        updated["stages"] = stages
        if delta.get("anglePreview"):
            updated["anglePreview"] = str(delta["anglePreview"]).strip()
        wc = str(delta.get("whatChanged") or "").strip()
        if wc:
            updated["whatChanged"] = wc
        else:
            updated.pop("whatChanged", None)
        if conf_note:
            updated["confirmationNote"] = conf_note

    # Sync stale timestamps & STATUS condition boxes so UI never contradicts updatedAt
    time_short = now_syd.strftime("%-I:%M %p %Z").replace("AM", "am").replace("PM", "pm")
    is_cricket_bb = str(updated.get("sport") or "") in ("BBL", "WBBL")
    fresh_status_val = (
        f"Confirmed post-toss (updated {time_short})"
        if is_cricket_bb
        else f"Lineups confirmed (updated {time_short})"
    )
    stale_status_tokens = ("xis due", "xi due", "due ~", "bat flip due", "pre-match", "pending (~", "pending (")
    for st_key in ("confirmed", "early"):
        st_obj = stages.get(st_key)
        if not isinstance(st_obj, dict):
            continue
        if st_key == "confirmed" or (st_key == "early" and not stages.get("confirmed")):
            st_obj["updated"] = syd_stamp
        conds = st_obj.get("conditions")
        if isinstance(conds, list):
            for c_item in conds:
                if not isinstance(c_item, dict):
                    continue
                lbl_up = str(c_item.get("label") or "").strip().upper()
                val_low = str(c_item.get("value") or "").strip().lower()
                if lbl_up == "STATUS" and any(tok in val_low for tok in stale_status_tokens):
                    c_item["value"] = fresh_status_val
    updated["stages"] = stages

    # Refresh liveNote if it only holds a stale "Updated <time>" string
    raw_ln = str(updated.get("liveNote") or "").strip()
    if raw_ln and re.match(r"^updated\s+\d{1,2}:\d{2}\b", raw_ln, flags=re.I):
        updated["liveNote"] = syd_stamp

    new_matches = [
        updated if m.get("slug") == slug else copy.deepcopy(m)
        for m in (existing.get("matches") or [])
    ]
    candidate = {
        "slateDate": existing.get("slateDate"),
        "matches": new_matches,
        "results": copy.deepcopy(existing.get("results") or []),
    }
    if isinstance(existing.get("editorPicks"), list) and existing["editorPicks"]:
        candidate["editorPicks"] = copy.deepcopy(existing["editorPicks"])
    return candidate


def build_single_settle_prompt(now_syd: dt.datetime, target_match: dict) -> str:
    """Lean Gemini prompt to settle ONE finished match into a results entry."""
    slug = str(target_match.get("slug") or "")
    sport = str(target_match.get("sport") or "")
    team_a = str(target_match.get("teamA") or "")
    team_b = str(target_match.get("teamB") or "")
    start_iso = str(target_match.get("startIso") or "")
    venue = str(target_match.get("venue") or "")
    read_type = str(target_match.get("readType") or "same-game")
    stages = target_match.get("stages") or {}
    st_key = "confirmed" if (is_match_confirmed(target_match) and isinstance(stages.get("confirmed"), dict) and stages["confirmed"].get("reads")) else "early"
    reads = (stages.get(st_key) or {}).get("reads") or []
    reads_json = json.dumps(reads, ensure_ascii=False)
    live_note = str(target_match.get("liveNote") or "").strip()
    live_ctx = f"\nLIVE SCORE SNAPSHOT: {live_note}" if live_note else ""

    return f"""Settle ONE completed GameScript match into a final result object right now ({now_syd.strftime('%a %-d %b %Y, %-I:%M %p %Z')}).

MATCH: {team_a} vs {team_b} ({sport}, slug: "{slug}")
START: {start_iso} | VENUE: {venue} | READ TYPE: {read_type}{live_ctx}
READS TO SETTLE: {reads_json}

INSTRUCTIONS:
0. CRITICAL: If the match has NOT finished yet (scheduled, upcoming, delayed pre-match, or still in progress), DO NOT settle it as Void or invent outcomes! Return ONLY: {{"notFinal": true, "reason": "Match has not finished yet"}}.
1. Use web search to verify the OFFICIAL final score and every single leg stat (including 1st-half goals, corners, cards, player boxscores, or DNP/void status).
2. If a player did not play / did not bat / did not face a ball, mark that leg {{"text": "...", "hit": false, "void": true, "voidReason": "Did not play"}} (or "Did not bat" for cricket).
3. Zero wagering, promotional, or bookmaker phrasing — strictly factual sports stats only.
4. Compute exact active hits/legCount (excluding void legs) and outcome ("Hit", "1 Leg Short", "X Legs Short", or "Void" if all legs voided).
5. Return ONLY valid JSON (no markdown fences, no extra prose) matching:
{{
  "id": "{slug}",
  "startIso": "{start_iso}",
  "league": "{sport}",
  "readType": "{read_type}",
  "match": "{team_a} vs {team_b}",
  "venue": "{venue}",
  "hits": 0,
  "legCount": 0,
  "outcome": "Hit | 1 Leg Short | X Legs Short | Void",
  "note": "Short final scoreline + factual summary",
  "legs": [
    {{"text": "Player/Team (Angle) — Exact final stat", "hit": true}}
  ]
}}"""


def main() -> int:
    parser = argparse.ArgumentParser(description="GameScript matches.json updater")
    parser.add_argument("--validate-only", action="store_true")
    parser.add_argument("--build-pages-only", action="store_true")
    parser.add_argument("--settle-only", action="store_true")
    parser.add_argument("--match-slug", default="", help="Update a single active match by slug")
    parser.add_argument("--lineup-hint", default="", help="Optional confirmed XI / batting order hint")
    parser.add_argument("--live-stats", action="store_true", help="Zero-token live score & player stats fetch")
    parser.add_argument("--settle-slug", default="", help="Settle a single active match into results (ESPN first, Gemini fallback)")
    args = parser.parse_args()

    if not MATCHES_PATH.exists():
        print(f"ERROR: {MATCHES_PATH} not found.", file=sys.stderr, flush=True)
        return 1

    existing = json.loads(MATCHES_PATH.read_text(encoding="utf-8"))

    if args.live_stats:
        now_syd = dt.datetime.now(SYDNEY_TZ)
        t_slug = (args.match_slug or "").strip()
        print(
            f"Running zero-token --live-stats for {now_syd.isoformat()} "
            f"(target={t_slug or 'all live matches'})",
            flush=True,
        )
        candidate, touched, notes = run_live_stats_update(existing, now_syd, target_slug=t_slug)
        for n in notes:
            print(f"  {n}", flush=True)
        if touched == 0:
            print("Live stats: 0 active matches updated (0 tokens). matches.json untouched.", flush=True)
            return 0
        try:
            validate_payload(candidate, existing.get("results", []))
            check_compliance(candidate)
        except Exception as exc:
            print(f"LIVE-STATS ABORTED (existing matches.json preserved): {exc}", file=sys.stderr, flush=True)
            return 1
        MATCHES_PATH.write_text(json.dumps(candidate, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        stats = generate_static_pages(candidate, Path("."))
        print(
            f"Live stats complete (0 tokens): updated {touched} match(es); "
            f"rebuilt {stats['match_pages']} match page(s), {stats['sitemap_urls']} sitemap URL(s).",
            flush=True,
        )
        return 0

    if args.settle_slug and args.settle_slug.strip():
        target_slug = args.settle_slug.strip()
        target_base = base_match_id(target_slug)
        now_syd = dt.datetime.now(SYDNEY_TZ)
        finished_ids = {base_match_id(r.get("id")) for r in (existing.get("results") or []) if isinstance(r, dict) and r.get("id")}
        if target_base in finished_ids:
            print(f"Match '{target_slug}' is already settled in results — refusing to overwrite.", flush=True)
            return 0
        target_match = next(
            (m for m in (existing.get("matches") or []) if m.get("slug") == target_slug or base_match_id(m.get("slug")) == target_base),
            None,
        )
        if not target_match:
            print(f"ERROR: Active match '{target_slug}' not found in matches.json.", file=sys.stderr, flush=True)
            return 1

        start_dt = parse_iso_timestamp(str(target_match.get("startIso") or ""))
        if start_dt is not None and start_dt > now_syd:
            print(
                f"SKIPPED --settle-slug '{target_match['slug']}': match has not started yet "
                f"(start={start_dt.isoformat()}, now={now_syd.isoformat()}). Keeping in active matches.",
                flush=True,
            )
            return 0

        print(f"Running --settle-slug for '{target_match['slug']}' (0-token ESPN first)...", flush=True)
        settled_obj = None
        source_label = "ESPN (0 tokens)"
        espn_res = espn_auto_settle_matches([target_match], existing.get("results", []), now_syd)
        if espn_res:
            settled_obj = espn_res[0]
        else:
            api_key = os.environ.get("GEMINI_API_KEY", "").strip()
            if not api_key:
                print(
                    f"ESPN could not settle '{target_match['slug']}' completely and GEMINI_API_KEY is missing.",
                    file=sys.stderr,
                    flush=True,
                )
                return 1
            source_label = f"Gemini ({MODEL})"
            print(f"ESPN skipped '{target_match['slug']}' — running lean single-match Gemini settlement...", flush=True)
            prompt = build_single_settle_prompt(now_syd, target_match)
            try:
                raw_text = call_gemini_rest(prompt, api_key, use_search=True, temperature=0.1, thinking_budget=MAIN_THINKING_BUDGET)
                settled_obj = parse_json_with_repair(raw_text, api_key)
                if not isinstance(settled_obj, dict):
                    raise ValueError("Settlement JSON was not an object")
                nf_reason = _is_non_final_settlement(settled_obj)
                if nf_reason:
                    print(
                        f"SKIPPED --settle-slug '{target_match['slug']}': {nf_reason}. "
                        f"Keeping match in active matches (matches.json untouched).",
                        flush=True,
                    )
                    return 0
                settled_obj["id"] = target_match["slug"]
                settled_obj["startIso"] = target_match.get("startIso") or settled_obj.get("startIso")
                settled_obj["league"] = target_match.get("sport") or settled_obj.get("league")
                settled_obj["match"] = f"{target_match.get('teamA', '')} vs {target_match.get('teamB', '')}".strip()
                settled_obj["venue"] = str(target_match.get("venue") or settled_obj.get("venue") or "")
                normalize_result(settled_obj)
                validate_result_item(settled_obj, f"settle_slug[{target_match['slug']}]")
                check_compliance(settled_obj)
            except Exception as exc:
                print(f"SETTLE-SLUG ABORTED (existing matches.json preserved): {exc}", file=sys.stderr, flush=True)
                return 1

        candidate = copy.deepcopy(existing)
        candidate["matches"] = [
            m for m in (candidate.get("matches") or [])
            if m.get("slug") != target_match["slug"] and base_match_id(m.get("slug")) != target_base
        ]
        # Remove any stale entry with same base id and prepend the settled result
        rem_results = [r for r in (candidate.get("results") or []) if base_match_id(r.get("id")) != target_base]
        candidate["results"] = [settled_obj] + rem_results
        try:
            validate_payload(candidate, existing.get("results", []))
            check_compliance({"results": [settled_obj]})
        except Exception as exc:
            print(f"SETTLE-SLUG VALIDATION FAILED (existing matches.json preserved): {exc}", file=sys.stderr, flush=True)
            return 1

        candidate["updatedAt"] = now_syd.isoformat()
        MATCHES_PATH.write_text(json.dumps(candidate, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        stats = generate_static_pages(candidate, Path("."))
        print(
            f"Settled '{target_match['slug']}' via {source_label}: {settled_obj.get('outcome')} "
            f"({settled_obj.get('hits')}/{settled_obj.get('legCount')}); "
            f"rebuilt {stats['match_pages']} match page(s), {stats['sitemap_urls']} sitemap URL(s).",
            flush=True,
        )
        return 0

    if args.match_slug and args.match_slug.strip():
        target_slug = args.match_slug.strip()
        lineup_hint = (args.lineup_hint or "").strip()
        api_key = os.environ.get("GEMINI_API_KEY", "").strip()
        if not api_key:
            print("ERROR: GEMINI_API_KEY environment variable is not set.", file=sys.stderr, flush=True)
            return 1
        finished_ids = {base_match_id(r.get("id")) for r in (existing.get("results") or []) if r.get("id")}
        if base_match_id(target_slug) in finished_ids:
            print(f"Match '{target_slug}' is already settled in results — skipping single-match update.", flush=True)
            return 0
        target_match = next(
            (m for m in (existing.get("matches") or []) if m.get("slug") == target_slug or base_match_id(m.get("slug")) == base_match_id(target_slug)),
            None,
        )
        if not target_match:
            print(f"ERROR: Active match '{target_slug}' not found in matches.json.", file=sys.stderr, flush=True)
            return 1
        now_syd = dt.datetime.now(SYDNEY_TZ)
        print(
            f"Running single-match update for '{target_match['slug']}' "
            f"(hint={'yes' if lineup_hint else 'auto-search'}) using model={MODEL}",
            flush=True,
        )
        prompt = build_single_match_prompt(now_syd, target_match, lineup_hint=lineup_hint)
        try:
            raw_text = call_gemini_rest(prompt, api_key, use_search=True, temperature=0.15, thinking_budget=MAIN_THINKING_BUDGET)
            delta = parse_json_with_repair(raw_text, api_key)
            candidate = apply_single_match_update(existing, target_match, delta, now_syd)
            check_compliance({"matches": [m for m in candidate["matches"] if m.get("slug") == target_match["slug"]]})
            validate_payload(candidate, existing.get("results", []))
        except Exception as exc:
            print(f"SINGLE-MATCH UPDATE ABORTED (existing matches.json preserved): {exc}", file=sys.stderr, flush=True)
            return 1
        MATCHES_PATH.write_text(json.dumps(candidate, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        stats = generate_static_pages(candidate, Path("."))
        print(
            f"Single-match update complete for '{target_match['slug']}': "
            f"changed={bool(delta.get('changed'))}; rebuilt {stats['match_pages']} match page(s), {stats['sitemap_urls']} sitemap URL(s).",
            flush=True,
        )
        return 0

    if args.validate_only:
        validate_payload(existing, existing.get("results", []))
        check_compliance(existing)
        print(
            f"DRY-RUN OK: {len(existing['matches'])} match(es), "
            f"{len(existing['results'])} result(s) passed schema & compliance checks."
        )
        return 0

    if args.build_pages_only:
        stats = generate_static_pages(existing, Path("."))
        print(f"STATIC PAGES OK: {stats['match_pages']} match page(s), {stats['sitemap_urls']} sitemap URL(s).")
        return 0

    if args.settle_only:
        now_syd = dt.datetime.now(SYDNEY_TZ)
        print(f"Running GameScript --settle-only (0 Gemini tokens) for {now_syd.isoformat()}", flush=True)
        espn_new_results = espn_auto_settle_matches(
            existing.get("matches", []),
            existing.get("results", []),
            now_syd,
        )
        updated_eps, ep_settled_n = espn_auto_settle_editor_picks(
            existing.get("editorPicks") or [],
            now_syd,
        )
        if not espn_new_results and ep_settled_n == 0:
            stats = generate_static_pages(existing, Path("."))
            print(
                f"Settle-only: 0 new ESPN results (0 tokens). matches.json untouched; "
                f"rebuilt {stats['match_pages']} match page(s), {stats['sitemap_urls']} sitemap URL(s).",
                flush=True,
            )
            return 0
        settled_ids = {base_match_id(r.get("id")) for r in espn_new_results if r.get("id")}
        merged_results = merge_results(existing.get("results", []), espn_new_results)
        remaining_matches = [
            m for m in existing.get("matches", [])
            if base_match_id(m.get("slug")) not in settled_ids
        ]
        candidate = {
            "slateDate": existing.get("slateDate"),
            "matches": remaining_matches,
            "results": merged_results,
        }
        if updated_eps:
            candidate["editorPicks"] = updated_eps
        try:
            validate_payload(candidate, existing.get("results", []))
            check_compliance(candidate)
        except Exception as exc:
            print(f"SETTLE-ONLY ABORTED (existing matches.json preserved): {exc}", file=sys.stderr, flush=True)
            return 1
        MATCHES_PATH.write_text(json.dumps(candidate, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        stats = generate_static_pages(candidate, Path("."))
        print(
            f"Settle-only complete (0 tokens): settled {len(espn_new_results)} match(es); "
            f"matches={len(candidate['matches'])}, results={len(candidate['results'])}; "
            f"generated {stats['match_pages']} match page(s), {stats['sitemap_urls']} sitemap URL(s).",
            flush=True,
        )
        return 0

    api_key = os.environ.get("GEMINI_API_KEY", "").strip()
    if not api_key:
        print("ERROR: GEMINI_API_KEY environment variable is not set.", file=sys.stderr, flush=True)
        return 1

    now_syd = dt.datetime.now(SYDNEY_TZ)
    print(f"Running GameScript update for {now_syd.isoformat()} using model={MODEL}", flush=True)

    # Zero-token ESPN first pass for finished matches AND pending Editor's Picks
    espn_new_results = espn_auto_settle_matches(
        existing.get("matches", []),
        existing.get("results", []),
        now_syd,
    )
    working_eps, ep_espn_n = espn_auto_settle_editor_picks(
        existing.get("editorPicks") or [],
        now_syd,
    )
    print(f"ESPN auto-settled {len(espn_new_results)} match(es), {ep_espn_n} Editor's Pick(s) (0 tokens).", flush=True)

    espn_settled_ids = {base_match_id(r.get("id")) for r in espn_new_results if r.get("id")}
    active_after_espn = [
        m for m in existing.get("matches", [])
        if base_match_id(m.get("slug")) not in espn_settled_ids
    ]
    skipped_manual_slugs: set[str] = set()
    matches_to_refresh: list[dict] = []
    for m in active_after_espn:
        skip_reason = _is_recently_manually_updated(m, now_syd)
        if skip_reason:
            skipped_manual_slugs.add(str(m.get("slug") or ""))
            print(f"Skipping '{m.get('slug')}' ({skip_reason}) — 0 tokens.", flush=True)
        else:
            matches_to_refresh.append(m)

    pending_eps = [
        ep for ep in working_eps
        if isinstance(ep, dict) and str(ep.get("outcome") or "") == "Pending"
    ]
    # Check if any pending Editor's Pick is past kickoff (could need Gemini settlement)
    pending_eps_past_start = [
        ep for ep in pending_eps
        if (parse_iso_timestamp(str(ep.get("startIso") or "")) or now_syd) <= now_syd
    ]

    if active_after_espn and not matches_to_refresh and not pending_eps_past_start:
        print(
            f"All {len(active_after_espn)} active match(es) were already updated manually/verified "
            f"and no pending Editor's Picks are past kickoff — skipping Gemini call (0 tokens).",
            flush=True,
        )
        if espn_new_results or ep_espn_n > 0:
            candidate = copy.deepcopy(existing)
            candidate["matches"] = active_after_espn
            candidate["results"] = merge_results(existing.get("results", []), espn_new_results)
            candidate["editorPicks"] = working_eps
            candidate["updatedAt"] = now_syd.isoformat()
            MATCHES_PATH.write_text(json.dumps(candidate, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
            stats = generate_static_pages(candidate, Path("."))
            print(
                f"Saved ESPN auto-settle results (0 tokens); rebuilt {stats['match_pages']} match page(s), {stats['sitemap_urls']} sitemap URL(s).",
                flush=True,
            )
        return 0

    working_existing = {
        "slateDate": existing.get("slateDate"),
        "matches": matches_to_refresh,
        "results": merge_results(existing.get("results", []), espn_new_results),
    }

    prompt = build_prompt(now_syd, working_existing)
    if pending_eps:
        ep_compact = json.dumps(
            [{"id": ep.get("id"), "league": ep.get("league"), "match": ep.get("match"), "startIso": ep.get("startIso"), "legs": ep.get("legs")} for ep in pending_eps],
            ensure_ascii=False,
        )
        prompt += (
            f"\n\nPENDING EDITOR'S PICKS TO SETTLE (if and ONLY if the match has officially FINISHED):\n"
            f"{ep_compact}\n"
            f'Include optional key "settledEditorPicks": [{{"id": "...", "outcome": "Hit"|"Miss"|"Void", "legs": [{{"text": "... (verified stat)", "hit": true|false, "void": true (only if DNP/DNB), "voidReason": "Did not bat"|"Did not play"}}]}}] '
            f"for any finished pick above. Omit unfinished picks. Use verified official boxscore stats only; mark DNB/DNP as void.\n"
        )
    try:
        raw_text = call_gemini_rest(prompt, api_key, use_search=True, temperature=0.15, thinking_budget=MAIN_THINKING_BUDGET)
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

        merged_results = merge_results(existing.get("results", []), espn_new_results + new_results_raw)
        merged_matches = merge_matches(
            existing.get("matches", []),
            model_delta["matches"],
            merged_results,
            now_syd=now_syd,
        )
        candidate = {
            "slateDate": model_delta["slateDate"],
            "matches": merged_matches,
            "results": merged_results,
        }
        if working_eps:
            candidate["editorPicks"] = merge_editor_picks(working_eps, model_delta.get("settledEditorPicks"))
        validate_payload(candidate, existing.get("results", []))
    except Exception as exc:
        print(f"UPDATE ABORTED (existing matches.json preserved): {exc}", file=sys.stderr, flush=True)
        return 1

    new_json = json.dumps(candidate, indent=2, ensure_ascii=False) + "\n"
    old_json = MATCHES_PATH.read_text(encoding="utf-8")
    if new_json == old_json:
        if not (Path("archive/index.html").exists() and Path("sitemap.xml").exists() and Path("robots.txt").exists()):
            stats = generate_static_pages(candidate, Path("."))
            print(f"No matches.json changes; generated static pages: {stats['match_pages']} match page(s).", flush=True)
        else:
            print("No changes detected in matches.json.", flush=True)
        return 0

    MATCHES_PATH.write_text(new_json, encoding="utf-8")
    stats = generate_static_pages(candidate, Path("."))
    print(
        f"Updated matches.json: slateDate={candidate['slateDate']!r}, "
        f"matches={len(candidate['matches'])}, results={len(candidate['results'])} "
        f"(+{len(candidate['results']) - len(existing.get('results', []))} new); "
        f"generated {stats['match_pages']} match page(s), {stats['sitemap_urls']} sitemap URL(s).",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
