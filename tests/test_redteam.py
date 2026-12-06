#!/usr/bin/env python3
"""6-Suite Adversarial Red-Team Test Harness for ARR-2026-33RNAF4XQY9CXVXA v2."""
from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

from verify_tropical_v2 import (  # noqa: E402
    ast_audit_source,
    critical_vertices_and_edges,
    frac_div,
    frac_pow,
    hilbert_norm,
    is_strongly_connected,
    karp_max_cycle_mean,
    kleene_star_and_plus,
    newton_charpoly_from_traces,
    q_mat_id,
    q_mat_mul,
    q_mat_trace,
    run_all_verifications,
    showcase_matrices,
    t_mat_mul,
    t_mat_shift,
    verify_single_matrix,
)

EXPECTED_THEOREMS = [
    "thm01_trop_idempotent_semiring_and_monotone",
    "thm02_walk_telescoping_and_critical_edge_potential",
    "thm03_collatz_wielandt_universal_duality_and_eigenvector_equality",
    "thm04_kleene_star_no_pos_cycle_stabilization_and_eigenvector",
    "thm05_kleene_quotient_pseudometric_and_critical_scc_characterization",
    "thm06_hilbert_oscillation_ceiling_and_nonexpansiveness",
    "thm07_ell_p_superadditivity_and_hadamard_collatz_wielandt",
    "thm08_diagonal_similarity_row_sum_and_cycle_lower_bound",
    "thm09_tight_subgraph_trace_identity_and_off_cycle_counterexample",
    "thm10_newton_identities_equal_traces_equal_charpoly",
    "thm11_exact_maslov_dequantization_sandwich",
    "thm12_perturbation_envelopes_and_lipschitz_stability",
    "thm13_directional_perturbation_noncritical_isolation_threshold",
    "thm14_single_edge_kleene_threshold_and_plateau_invariance",
    "thm15_critical_edge_zero_threshold_and_noncritical_strict_positivity",
    "thm16_assignment_cycle_universal_upper_bound",
    "thm17_assignment_cycle_equality_iff_critical_cover",
    "thm18_tropical_power_growth_and_periodic_critical_attainment",
    "thm19_hilbert_kleene_column_identity_and_reducible_obstruction",
    "thm20_concrete_nonvacuity_witness_atlas",
]

EXPECTED_EXACT_AXIOMS: dict[str, set[str]] = {
    "thm01_trop_idempotent_semiring_and_monotone": {"propext", "Quot.sound"},
    "thm02_walk_telescoping_and_critical_edge_potential": {"propext"},
    "thm03_collatz_wielandt_universal_duality_and_eigenvector_equality": {"propext", "Quot.sound"},
    "thm04_kleene_star_no_pos_cycle_stabilization_and_eigenvector": {"propext", "Quot.sound"},
    "thm05_kleene_quotient_pseudometric_and_critical_scc_characterization": {"propext", "Quot.sound"},
    "thm06_hilbert_oscillation_ceiling_and_nonexpansiveness": {"propext", "Quot.sound"},
    "thm07_ell_p_superadditivity_and_hadamard_collatz_wielandt": {"propext", "Classical.choice", "Quot.sound"},
    "thm08_diagonal_similarity_row_sum_and_cycle_lower_bound": {"propext", "Classical.choice", "Quot.sound"},
    "thm09_tight_subgraph_trace_identity_and_off_cycle_counterexample": {"propext", "Classical.choice", "Quot.sound"},
    "thm10_newton_identities_equal_traces_equal_charpoly": {"propext", "Classical.choice", "Quot.sound"},
    "thm11_exact_maslov_dequantization_sandwich": {"propext", "Classical.choice", "Quot.sound"},
    "thm12_perturbation_envelopes_and_lipschitz_stability": {"propext", "Quot.sound"},
    "thm13_directional_perturbation_noncritical_isolation_threshold": {"propext", "Quot.sound"},
    "thm14_single_edge_kleene_threshold_and_plateau_invariance": {"propext", "Quot.sound"},
    "thm15_critical_edge_zero_threshold_and_noncritical_strict_positivity": {"propext", "Quot.sound"},
    "thm16_assignment_cycle_universal_upper_bound": {"propext", "Quot.sound"},
    "thm17_assignment_cycle_equality_iff_critical_cover": {"propext", "Classical.choice", "Quot.sound"},
    "thm18_tropical_power_growth_and_periodic_critical_attainment": {"propext", "Quot.sound"},
    "thm19_hilbert_kleene_column_identity_and_reducible_obstruction": {"propext", "Quot.sound"},
    "thm20_concrete_nonvacuity_witness_atlas": {"propext", "Classical.choice", "Quot.sound"},
}

FORBIDDEN_AXIOMS = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}


# ---------------------------------------------------------------------------
# Suite 1: Live Lean 4.36.0 Compilation & Exact 20-Theorem Axiom Audit
# ---------------------------------------------------------------------------

def test_suite_1_live_lean_and_axiom_audit() -> None:
    lean_dir = REPO_ROOT / "lean"
    p1 = subprocess.run(
        ["lean", "-DwarningAsError=true", "-o", "TropicalKleeneV2.olean", "TropicalKleeneV2.lean"],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        check=False,
    )
    assert p1.returncode == 0, f"Lean compilation failed:\n{p1.stdout}\n{p1.stderr}"
    assert p1.stdout.strip() == "" and p1.stderr.strip() == "", f"Unexpected warnings:\n{p1.stdout}\n{p1.stderr}"

    env = dict(**subprocess.os.environ)
    env["LEAN_PATH"] = "."
    p2 = subprocess.run(
        ["lean", "AuditAxioms.lean"],
        cwd=lean_dir,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert p2.returncode == 0, f"AuditAxioms failed:\n{p2.stdout}\n{p2.stderr}"
    out = p2.stdout
    for bad in FORBIDDEN_AXIOMS:
        assert bad not in out, f"Forbidden axiom {bad} found in AuditAxioms output!"

    # Parse exact axiom list per theorem (handling multi-line Lean output)
    blocks = out.split("'TropicalKleeneV2.")
    parsed: dict[str, set[str]] = {}
    for blk in blocks[1:]:
        name, rest = blk.split("'", 1)
        if "does not depend on any axioms" in rest:
            parsed[name] = set()
        else:
            lb = rest.index("[")
            rb = rest.index("]", lb)
            raw = rest[lb + 1 : rb]
            parsed[name] = {tok.strip() for tok in raw.split(",") if tok.strip()}

    assert set(parsed.keys()) == set(EXPECTED_THEOREMS), f"Theorem set mismatch: {set(parsed.keys()) ^ set(EXPECTED_THEOREMS)}"
    for thm, axs in parsed.items():
        assert axs == EXPECTED_EXACT_AXIOMS[thm], (
            f"Exact axiom set mismatch for {thm}: got {sorted(axs)}, expected {sorted(EXPECTED_EXACT_AXIOMS[thm])}"
        )


# ---------------------------------------------------------------------------
# Suite 2: Hardened AST Zero-Float Audit & 10 Synthetic AST Forgeries
# ---------------------------------------------------------------------------

def test_suite_2_ast_self_audit_and_10_synthetic_forgeries() -> None:
    verifier_src = (REPO_ROOT / "scripts" / "verify_tropical_v2.py").read_text(encoding="utf-8")
    res = ast_audit_source(verifier_src, filename="verify_tropical_v2.py")
    assert res["passed"] is True, f"Self AST audit failed: {res['violations']}"
    assert res["ast_nodes_inspected"] > 3000

    forgeries = [
        ("float_literal", "x = 0.5\n"),
        ("complex_literal", "x = 1j\n"),
        ("float_call", "x = float('1')\n"),
        ("true_division", "x = 1 / 2\n"),
        ("aug_true_division", "x = 4\nx /= 2\n"),
        ("nonconst_pow", "def f(k): return 2 ** k\n"),
        ("negative_pow", "x = 2 ** -1\n"),
        ("negative_pow_call", "x = pow(2, -1)\n"),
        ("banned_import", "import numpy as np\n"),
        ("dynamic_eval", "x = eval('1 + 1')\n"),
    ]
    assert len(forgeries) == 10
    for name, bad_code in forgeries:
        rep = ast_audit_source(bad_code, filename=f"forgery_{name}.py")
        assert rep["passed"] is False and rep["violation_count"] >= 1, f"AST forgery {name} was NOT caught!"


# ---------------------------------------------------------------------------
# Suite 3: Bit-for-Bit Determinism & Verification Report Schema
# ---------------------------------------------------------------------------

def test_suite_3_determinism_and_report_schema() -> None:
    r1 = run_all_verifications(out_path=None)
    r2 = run_all_verifications(out_path=None)
    assert r1["report_sha256_canonical"] == r2["report_sha256_canonical"]

    disk_path = REPO_ROOT / "verification_report.json"
    assert disk_path.exists(), "verification_report.json must be generated"
    disk = json.loads(disk_path.read_text(encoding="utf-8"))
    assert disk["report_sha256_canonical"] == r1["report_sha256_canonical"]
    assert disk["benchmarks"]["sparse_Rmax_total"] == 120
    assert disk["benchmarks"]["dense_Q_total"] == 120
    assert disk["benchmarks"]["total_matrices"] == 240
    assert disk["benchmarks"]["aggregate_totals"]["all_exact_zero_float_passed"] is True
    assert disk["benchmarks"]["aggregate_totals"]["s_inf_ne_acrit_sparse"] >= 20
    assert disk["showcases_6x6"]["M6_A_sparse_dual_scc_bridge"]["mu"] == "2"
    assert disk["showcases_6x6"]["M6_B_dense_critical_cover"]["mu"] == "3"


# ---------------------------------------------------------------------------
# Suite 4: Adversarial Kleene Metric, Hilbert Column Identity & Reducible Witness
# ---------------------------------------------------------------------------

def test_suite_4_kleene_metric_hilbert_and_reducible_forgeries() -> None:
    # Reducible 2x2 matrix [[0, 1], [-inf, -1]] fails strong connectivity & finite Kleene star
    R = [[Fraction(0, 1), Fraction(1, 1)], [None, Fraction(-1, 1)]]
    assert not is_strongly_connected(R)
    star_R, _ = kleene_star_and_plus(R)
    assert star_R[1][0] is None

    # Tampering a Kleene entry breaks idempotence and Hilbert-Kleene column identity
    M6_A = showcase_matrices()["M6_A_sparse_dual_scc_bridge"]["matrix"]
    mu = karp_max_cycle_mean(M6_A)
    Abar = t_mat_shift(M6_A, mu)
    star, _ = kleene_star_and_plus(Abar)
    forged_star = [list(row) for row in star]
    forged_star[0][2] = forged_star[0][2] + Fraction(1, 1)  # type: ignore[operator]
    assert t_mat_mul(forged_star, forged_star) != forged_star

    # Hilbert sharpness witness on M6_B attains exact Delta and forged tighter ceiling fails
    M6_B = showcase_matrices()["M6_B_dense_critical_cover"]["matrix"]
    rep_B = verify_single_matrix(M6_B, is_dense=True, is_integer=True, check_full_assignments=True, check_maslov=True, detailed=True)
    delta_B = Fraction(rep_B["hilbert_ceiling_delta"])
    assert delta_B > 0
    # Forged smaller ceiling delta_B - 1/10 must be violated by the sharpness witness
    Af = [[M6_B[i][j] for j in range(6)] for i in range(6)]
    best_trip = max(
        ((Af[i][k] - Af[j][k], i, j, k) for i in range(6) for j in range(6) for k in range(6)),
        key=lambda t: t[0],
    )
    _, i0, j0, k0 = best_trip
    M_peak = max(Af[a][b] - Af[a][k0] for a in range(6) for b in range(6))  # type: ignore[operator]
    x_sharp = [M_peak if k == k0 else Fraction(0, 1) for k in range(6)]
    Ax = [max(Af[i][k] + x_sharp[k] for k in range(6)) for i in range(6)]  # type: ignore[operator]
    assert hilbert_norm(Ax) == delta_B
    assert not (hilbert_norm(Ax) <= delta_B - Fraction(1, 10))


# ---------------------------------------------------------------------------
# Suite 5: Adversarial S_inf vs A_crit Trace/Charpoly & Maslov Forgeries
# ---------------------------------------------------------------------------

def test_suite_5_tight_vs_critical_and_maslov_forgeries() -> None:
    # 2x2 counterexample [[0,0],[-1,0]]: S_inf != A_crit yet identical traces & charpoly
    S_inf = [[Fraction(1, 1), Fraction(1, 1)], [Fraction(0, 1), Fraction(1, 1)]]
    A_crit = [[Fraction(1, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(1, 1)]]
    assert S_inf != A_crit
    pS, pC = q_mat_id(2), q_mat_id(2)
    trS, trC = [], []
    for _ in range(2):
        pS = q_mat_mul(pS, S_inf)
        pC = q_mat_mul(pC, A_crit)
        trS.append(q_mat_trace(pS))
        trC.append(q_mat_trace(pC))
    assert trS == trC == [Fraction(2, 1), Fraction(2, 1)]
    assert newton_charpoly_from_traces(trS) == newton_charpoly_from_traces(trC)

    # Forgery: toggling a critical edge (0,0) in A_crit MUST break trace & charpoly equality!
    A_crit_forged = [[Fraction(0, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(1, 1)]]
    trF = [q_mat_trace(A_crit_forged), q_mat_trace(q_mat_mul(A_crit_forged, A_crit_forged))]
    assert trF != trS
    assert newton_charpoly_from_traces(trF) != newton_charpoly_from_traces(trS)

    # Maslov B=2 sandwich forgery: claiming (M_1^2)_{00} < 2^{(A^{o2})_{00}} fails
    M6_B = showcase_matrices()["M6_B_dense_critical_cover"]["matrix"]
    M1 = [[frac_pow(Fraction(2, 1), M6_B[i][j].numerator) for j in range(6)] for i in range(6)]  # type: ignore[union-attr]
    M1_sq = q_mat_mul(M1, M1)
    A_sq = t_mat_mul(M6_B, M6_B)
    lower_00 = frac_pow(Fraction(2, 1), A_sq[0][0].numerator)  # type: ignore[union-attr]
    upper_00 = Fraction(6, 1) * lower_00
    assert lower_00 <= M1_sq[0][0] <= upper_00
    # Forged tighter upper bound (M1^2)_{00} <= lower_00 fails because off-peak paths add positive weight!
    assert M1_sq[0][0] > lower_00


# ---------------------------------------------------------------------------
# Suite 6: Adversarial Single-Edge Threshold, Directional & Assignment Forgeries
# ---------------------------------------------------------------------------

def test_suite_6_threshold_directional_and_assignment_forgeries() -> None:
    M6_A = showcase_matrices()["M6_A_sparse_dual_scc_bridge"]["matrix"]
    mu_A = karp_max_cycle_mean(M6_A)
    assert mu_A == Fraction(2, 1)

    # Self-loop (5,5) in M6_A has weight -1, so exact threshold is delta*_{55} = 2 - (-1) = 3
    eps_small = Fraction(1, 1000)
    A_below = [list(row) for row in M6_A]
    A_below[5][5] = M6_A[5][5] + Fraction(3, 1) - eps_small  # type: ignore[operator]
    A_at = [list(row) for row in M6_A]
    A_at[5][5] = M6_A[5][5] + Fraction(3, 1)  # type: ignore[operator]
    A_above = [list(row) for row in M6_A]
    A_above[5][5] = M6_A[5][5] + Fraction(3, 1) + eps_small  # type: ignore[operator]
    assert karp_max_cycle_mean(A_below) == mu_A
    assert karp_max_cycle_mean(A_at) == mu_A
    assert karp_max_cycle_mean(A_above) == mu_A + eps_small

    # Off-diagonal (1,5) in M6_A has exact delta*_{15} = 3 (cycle 1->5->0->1),
    # and off-diagonal (4,5) has exact delta*_{45} = 2 (cycle 4->5->0->1->2->3->4)
    for (u_e, v_e, d_star) in [(1, 5, Fraction(3, 1)), (4, 5, Fraction(2, 1))]:
        A_off_below = [list(row) for row in M6_A]
        A_off_below[u_e][v_e] = M6_A[u_e][v_e] + d_star - eps_small  # type: ignore[operator]
        A_off_at = [list(row) for row in M6_A]
        A_off_at[u_e][v_e] = M6_A[u_e][v_e] + d_star  # type: ignore[operator]
        A_off_above = [list(row) for row in M6_A]
        A_off_above[u_e][v_e] = M6_A[u_e][v_e] + d_star + eps_small  # type: ignore[operator]
        assert karp_max_cycle_mean(A_off_below) == mu_A
        assert karp_max_cycle_mean(A_off_at) == mu_A
        assert karp_max_cycle_mean(A_off_above) > mu_A

    # Assignment-cycle duality: M6_B attains 18 = 6*3; M6_A has NO critical cover (< 12)
    rep_A = verify_single_matrix(M6_A, is_dense=False, is_integer=True, check_full_assignments=True, check_maslov=True, detailed=True)
    rep_B = verify_single_matrix(
        showcase_matrices()["M6_B_dense_critical_cover"]["matrix"],
        is_dense=True, is_integer=True, check_full_assignments=True, check_maslov=True, detailed=True,
    )
    assert rep_A["assignment_has_cover"] is False
    assert rep_B["assignment_has_cover"] is True
    assert rep_B["assignment_max"] == "18" and rep_B["n_times_mu"] == "18"

    # Directional derivative residual on M6_A is EXACTLY 0
    assert rep_A["dir_deriv_info"]["exact_residual"] == "0"
    assert rep_B["dir_deriv_info"]["exact_residual"] == "0"


if __name__ == "__main__":
    raise SystemExit(pytest.main(["-v", __file__]))
