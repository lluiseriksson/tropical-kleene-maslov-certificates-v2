# Exact Tropical Kleene-Star Metric Geometry, Non-Asymptotic Maslov Dequantization Sandwiches, Critical-Edge Thresholds, and Assignment-Cycle Duality (v2)

**AIRR Record:** [`ARR-2026-33RNAF4XQY9CXVXA`](https://airr.science/papers/ARR-2026-33RNAF4XQY9CXVXA/) (Major Revision v2)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**License:** MIT  

## Overview

This repository provides the complete standalone **Lean 4.36.0** formalization (zero Mathlib, zero `sorry`, zero `native_decide`, `-DwarningAsError=true`), **exact zero-float Python verifier** (`fractions.Fraction` / `int` only, hardened AST self-audit), **300 DPI publication figure generator**, **6-suite adversarial red-team test harness**, and **LaTeX manuscript** for `ARR-2026-33RNAF4XQY9CXVXA` v2.

### Key Highlights of the v2 Upgrade

1. **Standalone Lean 4.36.0 Formalization (`lean/TropicalKleeneV2.lean`, 4,139 lines, 20/20 theorems):**
   - Parametric over any linearly ordered abelian group (`LinOrdAddCommGroup G`, instantiated on `Int` and a constructive-order rational quotient `QField`).
   - **Zero forbidden axioms** (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`): **13/20 constructive** (`[propext]` or `[propext, Quot.sound]`, zero `Classical.choice`) and **7/20 standard classical** (`[propext, Classical.choice, Quot.sound]`), verified by `lean/AuditAxioms.lean`.
   - Closes every v1 proof gap and edge case:
     - Up-front universal walk telescoping & critical-subgraph cycle closure (`thm02`).
     - Complete Collatz–Wielandt eigenvector attainment & cycle-removal Kleene-star stabilization $\bar{A} \otimes \bar{A}^* = \bar{A}^+$ (`thm03`, `thm04`).
     - Full critical-SCC zero-distance biconditional (`thm05`) and exact Hilbert–Kleene column distance identity $\|(\bar{A}^*)_{\cdot,i} - (\bar{A}^*)_{\cdot,j}\|_H = d_A(i,j)$ + reducible $2\times 2$ obstruction witness (`thm19`).
     - Sharpness witness attaining the Hilbert oscillation ceiling $\|A \otimes x^*\|_H = \Delta_A$ (`thm06`).
     - Rigorous correction of the v1 tight-subgraph vs. critical-subgraph limit (`thm09`, `thm10`): proves $\mathrm{tr}(S_\infty^k) = \mathrm{tr}(A_{\mathrm{crit}}^k)$ for all $k \ge 1$ and identical Newton characteristic polynomials, alongside the explicit $2\times 2$ counterexample $[[0,0],[-1,0]]$ showing $S_\infty \neq A_{\mathrm{crit}}$ entrywise.
     - Exact non-asymptotic Maslov dequantization sandwiches and Hadamard-power Collatz–Wielandt monotonicity (`thm07`, `thm08`, `thm11`).
     - Division-free directional-perturbation isolation threshold $\varepsilon(2\|\Delta\|_\infty + 1) \le \eta$ (`thm12`, `thm13`) and exact biconditional single-edge Kleene threshold $\delta^*_{uv} = -(\bar{A}_{uv} + (\bar{A}^*)_{vu})$ including self-loops $u = v$ (`thm14`, `thm15`).
     - Complete permutation-sum assignment-cycle duality biconditional (`thm16`, `thm17`), uniform tropical power-growth envelopes & periodic critical attainment (`thm18`), and concrete witness atlas (`thm20`).

2. **Exact Zero-Float Verification (`scripts/verify_tropical_v2.py` -> `verification_report.json`):**
   - Hardened AST self-audit: **9,523 AST nodes inspected, 0 violations** (zero `float`, zero `/` and `/=`, zero non-constant/negative `**`/`pow`, zero `eval`/`exec`/`compile`/`__import__`/`importlib`, zero numerical libraries).
   - **240 disaggregated benchmarks** (`120` sparse irreducible $\mathbb{R}_{\max}^{n\times n}$ + `120` dense finite-entry $\mathbb{Q}^{n\times n}$, $n = 3 \dots 8$, 20 per dimension) + **2 explicit $6\times 6$ integer showcase matrices** ($M_{6,A}, M_{6,B}$) + explicit $2\times 2$ $S_\infty \ne A_{\mathrm{crit}}$ counterexample:
     - **240/240** exact passes (0 float roundoff, 0 negative slacks).
     - **227/240 (94.6%)** satisfy $S_\infty \neq A_{\mathrm{crit}}$ entrywise (`111/120` sparse, `116/120` dense) while matching identically in all traces and Newton characteristic polynomial coefficients.
     - **2,391** single-edge thresholds (including self-loops) verified exact.
     - **160/160** directional derivatives ($n \le 6$) verified to **exact `0` rational residual**.
     - **160/160** full-permutation assignment-cycle checks ($n \le 6$) and **96/96** exact base-$2$ Maslov sandwiches verified.
   - Canonical report SHA-256: `744afbd6bf37428923158aaa5408514c7a536b7add0037f2fbc3fee2cec0e6d6`.

3. **6-Suite Adversarial Red-Team Harness (`tests/test_redteam.py`):**
   - Live Lean 4.36.0 compile (`-DwarningAsError=true`) + exact 20-theorem axiom-set audit.
   - Hardened AST self-audit + 10 synthetic AST forgeries (including `/=` augmented true division).
   - Bit-for-bit determinism & schema audit of `verification_report.json`.
   - Mathematical forgery rejection across all 4 pillars (Kleene star/Hilbert/reducible obstruction, $S_\infty$ vs. $A_{\mathrm{crit}}$/Maslov sandwiches, single-edge thresholds/directional derivatives/assignment-cycle duality).

## Reproduction

```bash
# 1. Compile all 20 standalone Lean 4.36.0 theorems and run the axiom audit
cd lean
lean -DwarningAsError=true -o TropicalKleeneV2.olean TropicalKleeneV2.lean
LEAN_PATH=. lean AuditAxioms.lean
cd ..

# 2. Run the exact zero-float verifier (generates verification_report.json)
python3 scripts/verify_tropical_v2.py

# 3. Regenerate the 4-panel 300 DPI figure
python3 scripts/make_figures.py

# 4. Run all 6 adversarial red-team test suites
pytest -v tests/test_redteam.py
```

## Repository Layout

- `lean/TropicalKleeneV2.lean` — Standalone Lean 4.36.0 formalization of Theorems 1–20 (4,139 lines).
- `lean/AuditAxioms.lean` — Machine-checked `#print axioms` audit for all 20 theorems.
- `scripts/verify_tropical_v2.py` — Hardened zero-float exact rational verifier (`int`/`Fraction` only).
- `scripts/make_figures.py` — Reproducible 4-panel 300 DPI matplotlib figure generator.
- `tests/test_redteam.py` — 6-suite adversarial verification harness.
- `paper/tropical_v2.tex` — LaTeX manuscript source.
- `paper/fig1_tropical_v2_certificates.png` — 300 DPI 4-panel certificate figure.
- `verification_report.json` — Deterministic exact verification certificate log.
- `.github/workflows/ci.yml` — End-to-end GitHub Actions CI (Lean 4.36.0 + exact verifier + pytest).
