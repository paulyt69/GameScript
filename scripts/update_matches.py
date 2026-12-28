#!/usr/bin/env python3
"""Hands-free updater for GameScript matches.json using Gemini REST API + Google Search grounding.

Pure Python standard library (zero pip dependencies).
Preserves previously verified `results` entries and strictly validates schema & copy
before writing matches.json.
"""

from __future__ import annotations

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

ALLOWED_SPORTS = {"BBL", "WBBL", "NRL", "NRLW", "AFL", "A-League", "NFL", "NBA"}
ISO_OFFSET_RE = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\+(10|11):00$")
SLUG_RE = re.compile(r"^[a-z0-9-]+$")

# Strict content guard: reject any output containing these terms
BANNED_PATTERNS = [
    re.compile(r"\bgambl\w*", re.I),
    re.compile(r"\bwager\w*", re.I),
    re.compile(r"\bbet(?:s|ting|tor|tors)?\b", re.I),
    re.compile(r"\bbookmaker\w*", re.I),
    re.compile(r"\bodds\b", re.I),
    re.compile(r"\bstake\w*", re.I),
    re.compile(r"\bpayout\w*", re.I),
    re.compile(r"\bpromo\w*", re.I),
    re.compile(r"\bbonus\w*", re.I),
    re.compile(r"\boperator\w*", re.I),
    re.compile(r"\bpunter\w*", re.I),
    re.compile(r"\bSGM\b", re.I),
    re.compile(r"\bTAB\b"),
    re.compile(r"\bSportsbet\b", re.I),
    re.compile(r"\bLadbrokes\b", re.I),
    re.compile(r"\bBet365\b", re.I),
    re.compile(r"\bNeds\b", re.I),
    re.compile(r"\bPointsBet\b", re.I),
    re.compile(r"\bBlueBet\b", re.I),
    re.compile(r"\bguarantee\w*\b", re.I),
    re.compile(r"\bpricing\b", re.I),
    re.compile(r"\$\d+", re.I),
]

BBL_BANNED_TOTAL_RE = re.compile(r"\b(match total|over\s+\d+\.?\d*\s*runs|under\s+\d+\.?\d*\s*runs|powerplay|power surge)\b", re.I)


def build_prompt(now_syd: dt.datetime, existing: dict) -> str:
    slate_str = now_syd.strftime("%a %d %b %Y").replace(" 0", " ")
    time_str = now_syd.strftime("%Y-%m-%d %H:%M %Z (%z)")
    existing_json = json.dumps(existing, ensure_ascii=False, indent=2)

    return f"""You are the automated data updater for GameScript (gamescript.com.au), an independent Australian sports previews & player-stat reads website.

Current Sydney time: {time_str}
Target slateDate string: "{slate_str}"

Task (use Google Search grounding to check real, live, up-to-date information):
1. Check real upcoming fixtures for the next 24 to 48 hours across: BBL, WBBL, NRL, NRLW, AFL, A-League, NFL, NBA.
   - Prioritize active BBL|16 matches (and other active in-season competitions, capped at up to 3 featured matches per sport to keep output concise).
   - Keep inactive/off-season sports empty — NEVER invent fake or placeholder matches.
2. For each upcoming match, check if the toss / bat flip or final confirmed team sheet / starting XI has been announced.
   - If NOT yet confirmed or delayed, keep "defaultStage": "early" and "statusGroup": "early" with an honest updated timestamp. Do NOT fabricate confirmed XIs.
   - If clearly confirmed, set "defaultStage": "confirmed" and "statusGroup": "confirmed".
3. Check if any previously active match from existing matches.json has FINISHED cleanly with verified player stats.
   - Only append a completed result to "results" if the final match outcome and every single leg stat are clearly confirmed by search results.
   - NEVER fabricate a hit/miss, NEVER backdate results, and NEVER remove or alter any existing entry in "results".

Strict GameScript Rules (MUST follow 100%):
- Return ONLY a single raw JSON object (no markdown fences, no commentary, no explanation).
- ZERO mentions of gambling, betting, wagering, bookmakers, odds, stakes, payouts, bonus bets, promo labels, operators, or meta-omission phrases (like "operator/pricing details omitted").
- ZERO dollar signs ($) or "guaranteed" phrasing.
- BBL & WBBL: ALWAYS a 4-leg player core (1 batter +
Stage must be 'early' or 'confirmed'")
        if m["sport"] == "NRLW" and m.get("projectedScorelines"):
            raise ValueError(f"{lbl}: NRLW must not include projectedScorelines")
        stages = m["stages"]
        if not isinstance(stages, dict) or "early" not in stages or "confirmed" not in stages:
            raise ValueError(f"{lbl}: stages must include 'early' and 'confirmed'")
        validate_stage(stages["early"], f"{lbl}.stages.early", m["sport"])
        validate_stage(stages["confirmed"], f"{lbl}.stages.confirmed", m["sport"])

    existing_ids = {r.get("id") for r in existing_results if r.get("id")}
    new_ids = set()
    for i, r in enumerate(data["results"]):
        lbl = f"results[{i}]"
        for k in ("id", "startIso", "league", "match", "venue", "hits", "legCount", "outcome", "note", "legs"):
            if k not in r:
                raise ValueError(f"{lbl}: missing key '{k}'")
        if r["id"] in new_ids:
            raise ValueError(f"{lbl}: duplicate result id '{r['id']}'")
        new_ids.add(r["id"])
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

    missing = existing_ids - new_ids
    if missing:
        raise ValueError(f"Refusing to overwrite: existing result IDs were dropped: {sorted(missing)}")

    check_compliance(data)


def main() -> int:
    if not MATCHES_PATH.exists():
        print(f"ERROR: {MATCHES_PATH} not found.", file=sys.stderr)
        return 1

    existing = json.loads(MATCHES_PATH.read_text(encoding="utf-8"))

    # Optional --validate-only flag for local dry runs
    if "--validate-only" in sys.argv:
        validate_payload(existing, existing.get("results", []))
        print(
            f"DRY-RUN OK: {len(existing['matches'])} match(es), "
            f"{len(existing['results'])} result(s) passed schema & compliance checks."
        )
        return 0

    api_key = os.environ.get("GEMINI_API_KEY", "").strip()
    if not api_key:
        print("ERROR: GEMINI_API_KEY environment variable is not set.", file=sys.stderr)
        return 1

    now_syd = dt.datetime.now(SYDNEY_TZ)
    print(f"Running GameScript update for {now_syd.isoformat()} using model={MODEL}")

    prompt = build_prompt(now_syd, existing)
    try:
        raw_text = call_gemini_rest(prompt, api_key)
        candidate = extract_json_object(raw_text)
        validate_payload(candidate, existing.get("results", []))
    except Exception as exc:
        print(f"UPDATE ABORTED (existing matches.json preserved): {exc}", file=sys.stderr)
        return 0  # Leave repo clean without failing loudly on transient parse/search misses

    new_json = json.dumps(candidate, indent=2, ensure_ascii=False) + "\n"
    old_json = MATCHES_PATH.read_text(encoding="utf-8")
    if new_json == old_json:
        print("No changes detected in matches.json.")
        return 0

    MATCHES_PATH.write_text(new_json, encoding="utf-8")
    print(
        f"Updated matches.json: slateDate={candidate['slateDate']!r}, "
        f"matches={len(candidate['matches'])}, results={len(candidate['results'])}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
