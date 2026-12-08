#!/usr/bin/env python3
"""Cashback-Radar – Aktualisierung der Angebote.

Holt die RSS-Feeds aus data/quellen.json, ordnet jedes Angebot einer Kategorie zu,
erkennt Beträge und Enddaten, mischt die kuratierten Angebote aus data/kuratiert.json
dazu und schreibt alles nach data/deals.json. Die Website liest nur diese Datei.

Nur Python-Standardbibliothek – läuft ohne Installation (z. B. in GitHub Actions).

  python scripts/update.py                  # normal: Feeds aus dem Internet holen
  python scripts/update.py --fixtures DIR   # Test: Feeds aus lokalen Dateien lesen
"""
import argparse
import hashlib
import html
import json
import re
import sys
import time
import xml.etree.ElementTree as ET
from datetime import date, datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from pathlib import Path
from urllib.request import Request, urlopen

try:
    from zoneinfo import ZoneInfo
    TZ = ZoneInfo("Europe/Berlin")
except Exception:  # pragma: no cover
    TZ = timezone(timedelta(hours=1))

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/131.0 Safari/537.36")

# Wie lange ein Angebot ohne erkanntes Enddatum sichtbar bleibt (Tage nach Veröffentlichung)
HALTBAR = {"lebensmittel": 45, "drogerie": 45, "bank": 60, "geldanlage": 45, "kwk": 60,
           "energie": 60, "mobilfunk": 45, "versicherung": 60, "portale": 30, "gratis": 21}
MAX_PRO_KATEGORIE = 150

# Reihenfolge zählt: die erste passende Regel gewinnt.
R = lambda p: re.compile(p, re.I)
REGELN = [
    ("kwk", R(r"\bkwk\b|freunde?s?[- ]?werb|kunden[- ]?werb|empfehlungs(programm|prämie|bonus)|werbeprämie|für den werber|referral")),
    ("energie", R(r"\bstrom|\bgas\b|gastarif|gasvertr|ökostrom|wärmestrom|energieanbieter|stadtwerke")),
    ("versicherung", R(r"versicherung|\bkfz\b|haftpflicht|zahnzusatz|hausrat|\bhuk")),
    ("mobilfunk", R(r"allnet|mobilfunk|handyvertr|handytarif|sim[- ]?only|\besim|\bdsl\b|glasfaser|\bkabel\b|\b5g\b|\blte\b|\bo2\b|vodafone|telekom|magenta|congstar|lebara|klarmobil|freenet|otelo|datenvolumen|\b\d+ ?gb\b")),
    ("bank", R(r"girokonto|\bgiro\b|kreditkarte|debit ?card|debitkarte|kontowechsel|kontoumzug")),
    ("geldanlage", R(r"tagesgeld|festgeld|\bdepot|zinsen|\bzins\b|% ?p\.? ?a|\betf|sparplan|krypto|bitcoin|\bbtc\b|coinbase|\busdc|vermögensverw|broker|trade republic|scalable|etoro|\baktie|fonds|bondora|\bp2p|raisin|extrakonto")),
    ("bank", R(r"\bkonto|kontoeröffnung|startguthaben|bank\b|banking|\bvisa\b|mastercard|\bn26\b|revolut|\bing\b|\bdkb\b|comdirect|sparkasse|volksbank|postbank|consorsbank|commerzbank|openbank|\bc24\b|bunq|prämie")),
    ("drogerie", R(r"shampoo|dusch|zahnpast|zahnbürst|\bzahn|mundspül|\bdeo|rasier|klinge|creme|\bpflege|bodylotion|waschmittel|weichspül|spülmasch|geschirr|reiniger|putzmittel|windel|feuchttücher|\bhaar|kosmetik|make-?up|mascara|parfum|seife|tampon|\bdm\b|rossmann|\bmüller\b|budni|nivea|\bdove\b|gillette|lenor|ariel|persil|frosch|sensodyne|parodontax|colgate|oral-?b|tetesept|doppelherz|vitamin|magnesium|kreatin|nahrungsergänz|apothek|hundefutter|katzenfutter|tierfutter|\bhunde?\b|\bkatzen?\b|dentastix|cesar|pedigree|whiskas|sheba|\bforme\b|for me")),
    ("lebensmittel", R(r"kaffee|kapsel|\btee\b|milch|käse|joghurt|\bskyr|butter|\bbrot|aufstrich|chips|snack|riegel|schoko|\bsüß|bonbon|keks|suppe|eintopf|pizza|nudel|pasta|\breis\b|\bsauce|soße|ketchup|getränk|\bcola\b|coca|pepsi|fanta|\bbier\b|\bwein\b|\bsaft\b|mineralwasser|limo|energy ?drink|müsli|frosta|tiefkühl|\beis\b|lebensmittel|supermarkt|\brewe\b|edeka|\baldi\b|\blidl\b|kaufland|\bnetto\b|penny|globus|famila|jacobs|hochland|erasco|madegood|be-?kind|weihenstephan|leerdammer|mccain|arla|toffifee|ovomaltine|ben.s or|haribo|milka|nutella|oetker|maggi|knorr|iglo|wurst|fleisch|geflügel")),
    ("portale", R(r"shoop|topcashback|igraal|payback|deutschlandcard|cashback-?portal|scondoo|marktguru|smhaggle|coupies|reebate|lidl plus")),
    ("gratis", R(r"gratis|kostenlos|umsonst|freebie|geschenkt")),
]

TAGS = [
    ("Neukunden", R(r"neu-?kund")),
    ("Freunde werben", REGELN[0][1]),
    ("Ohne Kauf", R(r"kein(en)? kauf|ohne kauf")),
    ("Teil-Erstattung", R(r"teil[- ]?gzg|2 ?für ?1|2 kaufen,? ?1|1 ?\+ ?1|3x kaufen|hälfte zurück|\d+ ?% geld zurück")),
    ("Mehrfach", R(r"mehrfach")),
    ("Personalisiert", R(r"personalisiert")),
    ("Lokal", R(r"\blokal\b")),
    ("App", R(r"\bapp\b")),
]

MONATE = {m: i + 1 for i, m in enumerate(
    "januar februar märz april mai juni juli august september oktober november dezember".split())}
D = r"(\d{1,2})\.(\d{1,2})\.(\d{4}|\d{2}(?!\d))?"
SMILEY = re.compile(r"\((highfive|embarrassed|smile|smiley|wink|laugh|lol|rofl|sad|cool|crazy|love|heart|angry|cry|thumbsup|party|ok|tongue|surprised|confused|evil|sweat|unsure|devil|shock)\)", re.I)
EMOJI = re.compile("[\U0001F000-\U0001FAFF\u2600-\u27BF\uFE0F\u200D\u2B50\u2B06\u2194-\u21FF]")


# ---------------------------------------------------------------- Hilfen
def heute():
    return datetime.now(TZ).date()


def text(s):
    s = re.sub(r"<(script|style)[^>]*>.*?</\1>", " ", s or "", flags=re.S | re.I)
    s = re.sub(r"<[^>]+>", " ", s)
    s = html.unescape(s)
    s = SMILEY.sub(" ", s)                       # Smiley-Codes wie (highfive)
    s = EMOJI.sub(" ", s)
    return re.sub(r"\s+", " ", s).strip()


def kurz(s, n=210):
    if len(s) <= n:
        return s
    return s[:n].rsplit(" ", 1)[0].rstrip(",;:-–") + " …"


def zahl(s):
    s = s.replace(".", "").replace(",", ".")
    try:
        return float(s)
    except ValueError:
        return 0.0


def euro(v):
    return (f"{v:,.2f}".replace(",", "X").replace(".", ",").replace("X", ".")
            .replace(",00", ""))


def mach_datum(d, m, y, bezug):
    d, m = int(d), int(m)
    if not (1 <= d <= 31 and 1 <= m <= 12):
        return None
    explizit = bool(y)
    y = int(y) + (2000 if len(y) == 2 else 0) if y else bezug.year
    try:
        r = date(y, m, d)
    except ValueError:
        return None
    if r < bezug - timedelta(days=60) and not explizit:
        try:
            r = date(r.year + 1, m, d)
        except ValueError:
            return None
    return r


def daten(t, bezug):
    """Erkennt Start- und Enddatum in einem Text. Gibt (start, ende) zurück."""
    t = re.sub(r"(\d{1,2})\.?\s*(" + "|".join(MONATE) + r")\s*(\d{4})?",
               lambda m: f"{m.group(1)}.{MONATE[m.group(2).lower()]}.{m.group(3) or ''}", t, flags=re.I)
    start = ende = None
    m = re.search(D + r"\s*(?:-|–|—|bis)\s*" + D, t)
    if m:
        ende = mach_datum(*m.groups()[3:], bezug)
        start = mach_datum(*m.groups()[:3], bezug)
        if start and ende and start > ende:
            start = None
    if not ende:
        m = re.search(r"(?:bis(?: zum| einschließlich| inkl\.?)?|endet(?: am)?|gültig bis|nur bis|teilnahmeschluss:?|einsendeschluss:?|aktionsende:?)\s*" + D, t, re.I)
        if m:
            ende = mach_datum(*m.groups(), bezug)
    if not start:
        m = re.search(r"\bab(?: dem)?\s*" + D, t, re.I)
        if m:
            start = mach_datum(*m.groups(), bezug)
    return start, ende


def betrag(titel):
    """Kurzes Etikett (z. B. '250 €', '3,75 % Zinsen', 'Gratis') und Sortierwert."""
    t = titel
    n = r"(\d{1,3}(?:\.\d{3})+|\d+)(?:,(\d{1,2}))?"
    werte = []
    for m in re.finditer(n + r"\s?(?:€|eur\b|euro\b)\s*(?:\w+\s){0,2}?(\w*(?:prämie|bonus|cashback|startguthaben|gutschrift|zurück|kwk|gewinn|in usdc|guthaben|geschenkt|rabatt|vorteil|auszahlung|werbung|\bcb\b))", t, re.I):
        vorher = t[max(0, m.start() - 8):m.start()].lower()
        werte.append((zahl(m.group(1) + ("," + m.group(2) if m.group(2) else "")), "max" in vorher))
    for m in re.finditer(r"\(=\s?" + n + r"\s?(?:€|eur\b|euro\b)\)", t, re.I):
        werte.append((zahl(m.group(1) + ("," + m.group(2) if m.group(2) else "")), False))
    for m in re.finditer(r"(prämie|bonus|cashback|startguthaben|gutschrift|bis zu|kwk|\bcb\b)\s*(?:von|in höhe von|:)?\s*" + n + r"\s?(?:€|eur\b|euro\b)", t, re.I):
        werte.append((zahl(m.group(2) + ("," + m.group(3) if m.group(3) else "")), "max" in t[max(0, m.start() - 8):m.start()].lower()))
    proz = re.search(r"(\d+(?:,\d+)?)\s?%\s?(cashback|bonus|geld zurück|rabatt|zurück)", t, re.I)
    if werte and not (proz and all(cap for _, cap in werte)):
        v = max(w for w, _ in werte)
        return f"{euro(v)} €", v
    m = re.search(r"(\d+(?:,\d+)?)\s?%\s?(?:p\.?\s?a\.?|zinsen)", t, re.I) or re.search(r"(\d+(?:,\d+)?)\s?%\s?zins", t, re.I)
    if m:
        return f"{m.group(1)} % Zinsen", zahl(m.group(1)) / 100
    m = proz
    if m and m.group(1) != "100":
        return f"{m.group(1)} % zurück", zahl(m.group(1)) / 100
    if re.search(r"gratis|kostenlos|100 ?%|umsonst|geschenkt|voller kaufpreis", t, re.I) and not re.search(r"teil", t, re.I):
        return "Gratis", 0.0
    if TAGS[3][1].search(t):
        return "Teil zurück", 0.0
    if re.search(r"\bgzg\b|geld[- ]zurück", t, re.I):
        return "Geld zurück", 0.0
    return None, 0.0


def kategorie(titel, beschreibung, standard):
    for teil in (titel, titel + " " + beschreibung):
        for cat, rx in REGELN:
            if rx.search(teil):
                return cat
    return standard


def deal_id(link, titel=""):
    return hashlib.sha1((link or titel).encode()).hexdigest()[:12]


# ---------------------------------------------------------------- Feeds
def lade(url, versuche=3):
    letzter = None
    for i in range(versuche):
        try:
            req = Request(url, headers={
                "User-Agent": UA,
                "Accept": "application/rss+xml, application/xml;q=0.9, text/xml;q=0.8, */*;q=0.5",
                "Accept-Language": "de-DE,de;q=0.9"})
            with urlopen(req, timeout=25) as r:
                return r.read()
        except Exception as e:  # noqa: BLE001
            letzter = e
            time.sleep(3 * (i + 1))
    raise RuntimeError(str(letzter))


def parse(xml_bytes):
    xml_bytes = re.sub(rb"[\x00-\x08\x0b\x0c\x0e-\x1f]", b"", xml_bytes)
    root = ET.fromstring(xml_bytes)
    out = []
    for it in root.iter("item"):
        def t(tag):
            el = it.find(tag)
            return (el.text or "").strip() if el is not None else ""
        e = {"title": t("title"), "link": t("link"), "desc": t("description"), "pub": t("pubDate"),
             "cats": [(c.text or "").strip() for c in it.findall("category")], "merchant": None, "price": None}
        for el in it:
            if el.tag.endswith("}merchant"):
                e["merchant"], e["price"] = el.get("name"), el.get("price")
        out.append(e)
    atom = "{http://www.w3.org/2005/Atom}"
    for it in root.iter(atom + "entry"):
        ln = it.find(atom + "link")
        out.append({"title": (it.findtext(atom + "title") or "").strip(),
                    "link": ln.get("href") if ln is not None else "",
                    "desc": it.findtext(atom + "summary") or it.findtext(atom + "content") or "",
                    "pub": it.findtext(atom + "updated") or it.findtext(atom + "published") or "",
                    "cats": [], "merchant": None, "price": None})
    return out


def zeit(s):
    if not s:
        return None
    try:
        d = parsedate_to_datetime(s)
    except (TypeError, ValueError):
        try:
            d = datetime.fromisoformat(s.replace("Z", "+00:00"))
        except ValueError:
            return None
    if d.tzinfo is None:
        d = d.replace(tzinfo=timezone.utc)
    return d.astimezone(TZ)


def verarbeite(roh, quelle, jetzt):
    titel = text(roh["title"])
    hot = None
    m = re.match(r"^(-?\d+)°\s*-\s*", titel)
    if m:
        hot, titel = int(m.group(1)), titel[m.end():]
    titel = re.sub(r"^[^\w\[\(„\"*]+", "", titel).strip()
    link = roh["link"].strip()
    if not titel or not link or "/magazin/" in link:
        return None
    if re.search(r"\*?endet\*|abgelaufen|\bexpired\b", titel, re.I) and re.search(r"\*endet\*|abgelaufen", titel, re.I):
        return None
    filt = quelle.get("nur_wenn")
    if filt and not re.search(filt, titel, re.I):
        return None
    pub = zeit(roh["pub"]) or jetzt
    beschr = text(roh["desc"])
    merchant = (roh.get("merchant") or "").strip(" :") or None
    if roh.get("price") and beschr.startswith(roh["price"]):
        beschr = beschr[len(roh["price"]):].lstrip(" -–")
    if roh.get("merchant") and beschr.startswith(roh["merchant"]):
        beschr = beschr[len(roh["merchant"]):].lstrip(" :-–")
    beschr = re.sub(r"^(servus|hallo|hi|moin|huhu|hey|guten (abend|morgen|tag)|liebe)[^.!?]{0,30}[.!?]\s*", "", beschr, flags=re.I)
    cat = kategorie(titel, beschr + " " + " ".join(roh.get("cats") or []), quelle.get("kategorie", "gratis"))
    start, ende = daten(titel, pub.date())
    if not ende:
        s2, e2 = daten(beschr[:400], pub.date())
        ende = e2
        start = start or s2
    label, wert = betrag(titel)
    if not label and cat == "gratis" and quelle.get("kategorie") == "gratis":
        label = "Gratis"
    alles = titel + " " + beschr[:300]
    tags = [n for n, rx in TAGS if rx.search(alles if n != "Teil-Erstattung" else titel)]
    return {
        "id": deal_id(link), "title": titel, "link": link, "cat": cat, "src": quelle["name"],
        "merchant": merchant, "desc": kurz(beschr), "badge": label, "value": round(wert, 2),
        "start": start.isoformat() if start else None, "end": ende.isoformat() if ende else None,
        "pub": pub.isoformat(timespec="minutes"), "seen": jetzt.isoformat(timespec="minutes"),
        "tags": tags, "hot": hot, "curated": False, "evergreen": False,
    }


def kuratiert(jetzt):
    p = DATA / "kuratiert.json"
    if not p.exists():
        return []
    roh = json.loads(p.read_text(encoding="utf-8"))
    out = []
    for a in roh.get("angebote", []):
        ende = a.get("bis")
        if ende and date.fromisoformat(ende) < heute():
            continue
        label, wert = a.get("betrag"), a.get("wert")
        if label is None:
            label, wert = betrag(a["titel"])
        out.append({
            "id": deal_id(a.get("link", "") + "|" + a["titel"]) + "k", "title": a["titel"], "link": a.get("link", ""),
            "cat": a["kategorie"], "src": a.get("quelle", "Redaktion"), "merchant": a.get("anbieter"),
            "desc": a.get("text", ""), "badge": label, "value": wert or 0,
            "start": a.get("ab"), "end": ende, "pub": a.get("stand", jetzt.date().isoformat()) + "T08:00+01:00",
            "seen": a.get("stand", jetzt.date().isoformat()) + "T08:00+01:00",
            "tags": a.get("tags", []), "hot": None, "curated": True, "evergreen": bool(a.get("dauerhaft")),
        })
    return out


# ---------------------------------------------------------------- Ablauf
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--fixtures", help="Ordner mit gespeicherten Feeds (Dateiname = slug der Quelle)")
    ap.add_argument("--heute", help="Datum für Tests, YYYY-MM-DD")
    args = ap.parse_args()

    jetzt = datetime.now(TZ)
    if args.heute:
        jetzt = datetime.fromisoformat(args.heute + "T09:00").replace(tzinfo=TZ)
    tag = jetzt.date()
    global heute
    heute = lambda: tag  # noqa: E731

    cfg = json.loads((DATA / "quellen.json").read_text(encoding="utf-8"))
    alt_pfad = DATA / "deals.json"
    alt = {}
    if alt_pfad.exists():
        try:
            for d in json.loads(alt_pfad.read_text(encoding="utf-8")).get("deals", []):
                if not d.get("curated"):
                    alt[d["id"]] = d
        except (ValueError, KeyError):
            alt = {}

    status, neu = [], {}
    for q in cfg["quellen"]:
        if q.get("aus"):
            continue
        slug = re.sub(r"[^a-z0-9]+", "-", q["name"].lower()).strip("-")
        try:
            if args.fixtures:
                f = Path(args.fixtures) / f"{slug}.xml"
                if not f.exists():
                    continue
                roh = f.read_bytes()
            else:
                roh = lade(q["url"])
            eintraege = parse(roh)
            n = 0
            for e in eintraege:
                d = verarbeite(e, q, jetzt)
                if d:
                    n += 1
                    if d["id"] in alt:
                        d["seen"] = alt[d["id"]].get("seen", d["seen"])
                    neu[d["id"]] = d
            status.append({"name": q["name"], "ok": True, "count": n})
            print(f"✔ {q['name']}: {n} Angebote")
        except Exception as e:  # noqa: BLE001
            status.append({"name": q["name"], "ok": False, "count": 0, "error": str(e)[:160]})
            print(f"✘ {q['name']}: {e}", file=sys.stderr)

    alle = {**alt, **neu}
    behalten = []
    for d in alle.values():
        if d.get("end") and date.fromisoformat(d["end"]) < tag:
            continue
        pub = datetime.fromisoformat(d["pub"]).date()
        if not d.get("end") and pub < tag - timedelta(days=HALTBAR.get(d["cat"], 30)):
            continue
        behalten.append(d)
    behalten.sort(key=lambda d: d["pub"], reverse=True)
    zaehler, final = {}, []
    for d in behalten:
        zaehler[d["cat"]] = zaehler.get(d["cat"], 0) + 1
        if zaehler[d["cat"]] <= MAX_PRO_KATEGORIE:
            final.append(d)
    final = kuratiert(jetzt) + final
    final.sort(key=lambda d: d["pub"], reverse=True)

    ok = sum(1 for s in status if s["ok"])
    out = {"updated": jetzt.isoformat(timespec="minutes"), "sources": status, "count": len(final), "deals": final}
    alt_pfad.write_text(json.dumps(out, ensure_ascii=False, indent=0, separators=(",", ":")), encoding="utf-8")
    print(f"→ {len(final)} aktive Angebote gespeichert ({ok}/{len(status)} Quellen erreichbar)")
    if ok == 0 and status:
        sys.exit(1)


if __name__ == "__main__":
    main()
