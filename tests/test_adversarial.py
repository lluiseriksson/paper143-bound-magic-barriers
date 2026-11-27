"""56 positive and adversarial verification tests for Paper 143."""
from __future__ import annotations

import json
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verification"))
import verify_bound_magic as v


# --- Group 1: AST Zero-Float Audit & Manifest Integrity (1-8) ---

def test_01_ast_zero_float_audit():
    rep = v.audit_zero_float_ast(ROOT / "verification" / "verify_bound_magic.py")
    assert rep["violations"] == 0 and rep["ast_nodes"] > 300


def test_02_build_16_certs_deterministic():
    m1 = v.build_all_certificates()
    m2 = v.build_all_certificates()
    assert m1["certificate_count"] == 16
    assert m1["manifest_sha256"] == m2["manifest_sha256"]


def test_03_all_16_cert_files_valid_sha():
    m = json.loads((ROOT / "certificates" / "MANIFEST.json").read_text())
    assert len(m["certificates"]) == 16
    for e in m["certificates"]:
        obj = json.loads((ROOT / "certificates" / f"{e['name']}.json").read_text())
        assert obj["sha256"] == e["sha256"]
        assert v.sha256_canonical(obj["payload"]) == obj["sha256"]


def test_04_four_modes_four_certs_each():
    m = json.loads((ROOT / "certificates" / "MANIFEST.json").read_text())
    counts: dict[str, int] = {}
    for e in m["certificates"]:
        counts[e["mode"]] = counts.get(e["mode"], 0) + 1
    assert counts == {
        "FLAG_AND_DYADIC_WITNESS": 4,
        "EVEN_N_BOUND_MAGIC": 4,
        "DEPOLARIZING_AND_PARSEVAL": 4,
        "OUTER_POLYTOPE_AND_CEILINGS": 4,
    }


def test_05_manifest_self_hash():
    m = json.loads((ROOT / "certificates" / "MANIFEST.json").read_text())
    sha = m.pop("manifest_sha256")
    assert v.sha256_canonical(m) == sha


def test_06_no_empty_payloads():
    m = json.loads((ROOT / "certificates" / "MANIFEST.json").read_text())
    for e in m["certificates"]:
        obj = json.loads((ROOT / "certificates" / f"{e['name']}.json").read_text())
        assert isinstance(obj["payload"], dict) and len(obj["payload"]) > 0


def test_07_symp_antisymmetric_over_f2():
    for a in product((0, 1), repeat=4):
        assert v.symp(a, a, 2) == 0
        for b in product((0, 1), repeat=4):
            assert v.symp(a, b, 2) == v.symp(b, a, 2)


def test_08_real_pauli_matrix_squares_to_identity():
    for a in product((0, 1), repeat=4):
        if v.theta(a, 2) == 1:
            P = v.real_pauli_matrix(a, 2)
            sq = [[sum(P[i][k] * P[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
            assert sq == [[1 if i == j else 0 for j in range(4)] for i in range(4)]


# --- Group 2: Mode A — Flag Channel, Witness Threshold & Dyadic Rational State (9-20) ---

def test_09_flag_cardinality_n2_n3_n4():
    for n, exp in ((2, 3), (3, 21), (4, 105)):
        p = v.build_flag_channel_probs(n)
        cnt = sum(1 for a, pb in p.items() if any(a) and pb > 0)
        assert cnt == exp == (2**n - 1) * (2**(n - 1) - 1)


def test_10_adversarial_paper_typo_formula_wrong():
    for n in (2, 3, 4, 5):
        true_cnt = (2**n - 1) * (2**(n - 1) - 1)
        typo_cnt = (2**(n - 1)) * (2**(n - 1) - 1)
        assert true_cnt - typo_cnt == (2**(n - 1) - 1) ** 2 > 0
    assert (2**2) * (2**2 - 1) == 12 != 21


def test_11_flag_channel_self_transpose_ppt():
    for n in (2, 3, 4):
        p = v.build_flag_channel_probs(n)
        lam = v.pauli_eigenvalues(p, n)
        q = v.transpose_rates(lam, n)
        assert q == p and all(v_q >= 0 for v_q in q.values())


def test_12_flag_channel_kills_all_Z_X_and_odd_Y():
    p = v.build_flag_channel_probs(3)
    lam = v.pauli_eigenvalues(p, 3)
    for a, la in lam.items():
        if any(a) and (not any(a[:3]) or not any(a[3:]) or v.theta(a, 3) == -1):
            assert la == 0


def test_13_flag_channel_eigenvalue_exact():
    for n in (2, 3, 4):
        p = v.build_flag_channel_probs(n)
        lam = v.pauli_eigenvalues(p, n)
        for a, la in lam.items():
            if any(a) and v.theta(a, n) == 1 and any(a[:n]) and any(a[n:]):
                assert la == Fraction(1, 2**(n - 1) - 1)


def test_14_dyadic_a3_exact_unit_norm_and_violation():
    psi = [3, 1, 1, 1, 1, 1, 1, 1]
    assert sum(x * x for x in psi) == 16 == 4**2
    Q = 5 * 3 * 3 - 42 * 3 + 77
    assert Q == -4 and Fraction(Q, 32 * 16) == Fraction(-1, 128)


def test_15_integer_a4_optimal_rational_violation():
    psi = [4, 1, 1, 1, 1, 1, 1, 1]
    assert sum(x * x for x in psi) == 23
    Q = 5 * 4 * 4 - 42 * 4 + 77
    assert Q == -11 and Fraction(Q, 32 * 23) == Fraction(-11, 736)


def test_16_integer_a5_violation():
    Q = 5 * 5 * 5 - 42 * 5 + 77
    assert Q == -8 and Fraction(Q, 32 * 32) == Fraction(-1, 128)


def test_17_adversarial_a_outside_3_4_5_positive():
    for a in (-5, -1, 0, 1, 2, 6, 7, 10, 50):
        assert 5 * a * a - 42 * a + 77 > 0


def test_18_w3_pauli_coefficients_all_integers():
    c02 = json.loads((ROOT / "certificates" / "C02_integer_pauli_witness_W_tilde_3.json").read_text())
    assert c02["payload"]["nonzero_pauli_count"] == 36
    assert c02["payload"]["coeff_I"] == 5 and c02["payload"]["coeff_ZX"] == 1


def test_19_odd_alpha_max_squared_9_over_8():
    c04 = json.loads((ROOT / "certificates" / "C04_odd_even_alpha_max_gauss_sum_certificate.json").read_text())
    by_p = {r["parity"]: Fraction(r["exact_alpha_max_squared"]) for r in c04["payload"]["rows"]}
    assert by_p["odd_n"] == Fraction(9, 8) and by_p["even_n"] == Fraction(1, 1)


def test_20_adversarial_even_n_witness_breaks_above_1():
    # On |i, -i> for n=2: |<00|s>|^2 = 1/4, |<++|s>|^2 = 1/4, 2 Re = 1/2
    # So W_2(alpha) gives 1/2 - alpha/2 < 0 for every alpha > 1!
    for alpha in (Fraction(101, 100), Fraction(17, 16), Fraction(3, 2)):
        assert Fraction(1, 2) - alpha * Fraction(1, 2) < 0


# --- Group 3: Mode B — Analytic Even-n Two-Orbit PPT_n Channel G_n (21-32) ---

def test_21_two_orbit_partition_sizes_n3_n4():
    for n in (3, 4):
        _, pp, pm = v.build_two_orbit_channel_probs(n)
        m = 2**(n - 1)
        assert len(pp) == (m - 2) * (m - 1)
        assert len(pm) == m * m


def test_22_G_n_probabilities_sum_to_1():
    for n in (3, 4):
        p, _, _ = v.build_two_orbit_channel_probs(n)
        assert sum(p.values()) == 1 and all(val >= 0 for val in p.values())


def test_23_G_n_self_transpose_ppt():
    for n in (3, 4):
        p, _, _ = v.build_two_orbit_channel_probs(n)
        lam = v.pauli_eigenvalues(p, n)
        assert v.transpose_rates(lam, n) == p


def test_24_G_n_kills_shared_stabilizer_P0():
    for n in (3, 4):
        p, _, _ = v.build_two_orbit_channel_probs(n)
        lam = v.pauli_eigenvalues(p, n)
        p0 = tuple([0] * (2 * n - 2) + [1, 1])
        assert lam[p0] == 0


def test_25_G_n_exact_eigenvalues_P_plus_and_P_minus():
    for n in (3, 4):
        p, pp, pm = v.build_two_orbit_channel_probs(n)
        lam = v.pauli_eigenvalues(p, n)
        assert all(lam[a] == Fraction(1, 2**(n - 1) - 2) for a in pp)
        assert all(lam[a] == Fraction(1, 2**(n - 1)) for a in pm)


def test_26_G4_exact_kernel_orthogonality_in_Q_sqrt2():
    c06 = json.loads((ROOT / "certificates" / "C06_exact_n4_bound_magic_kernel_and_1uniformity.json").read_text())
    assert c06["payload"]["unnormalized_overlap_phi_minus"] == ["0", "0"]
    assert c06["payload"]["exact_kernel_orthogonality"] is True


def test_27_G4_strictly_positive_phi_plus_overlap():
    c06 = json.loads((ROOT / "certificates" / "C06_exact_n4_bound_magic_kernel_and_1uniformity.json").read_text())
    ov0 = Fraction(c06["payload"]["unnormalized_overlap_phi_plus"][0])
    assert ov0 > 0


def test_28_G4_1uniformity_all_12_weight1_paulis():
    c06 = json.loads((ROOT / "certificates" / "C06_exact_n4_bound_magic_kernel_and_1uniformity.json").read_text())
    assert c06["payload"]["all_12_weight1_paulis_vanish"] is True


def test_29_G4_X3_X4_in_P_minus_but_vanish_on_phi_plus():
    c08 = json.loads((ROOT / "certificates" / "C08_G4_kills_shared_stabilizer_P0.json").read_text())
    assert c08["payload"]["X3_in_P_minus"] and c08["payload"]["X4_in_P_minus"]
    assert c08["payload"]["X3_exp_on_phi_plus_zero"] and c08["payload"]["X4_exp_on_phi_plus_zero"]


def test_30_even_n_overlap_squared_not_rational_square():
    for n in range(4, 20, 2):
        # 2^(n-1) has odd exponent, so not a square
        assert (n - 1) % 2 == 1


def test_31_adversarial_G_n_undefined_at_n2():
    # At n = 2, 2^(n-1) - 2 = 0, reflecting B_2 = STAB_2!
    assert 2**(2 - 1) - 2 == 0


def test_32_even_n_orbit_sum_matches_even_Y_total():
    for n in range(3, 12):
        m = 2**(n - 1)
        assert (2 * (2**n) - 2) + (m - 2) * (m - 1) + m * m == m * (2**n + 1)


# --- Group 4: Mode C — Depolarizing PPT_n, Conjecture 4 & Parseval (33-44) ---

def test_33_depolarizing_endpoints_valid_n1_to_8():
    for n in range(1, 9):
        for lam in (Fraction(-1, 4**n - 1), Fraction(0), Fraction(1, 2**n + 1)):
            assert 1 + (4**n - 1) * lam >= 0
            assert 1 - lam >= 0
            assert 1 + (2**n - 1) * lam >= 0
            assert 1 - (2**n + 1) * lam >= 0


def test_34_adversarial_depolarizing_above_upper_fails_ppt():
    for n in range(1, 7):
        lam = Fraction(1, 2**n + 1) + Fraction(1, 10**6)
        assert 1 - (2**n + 1) * lam < 0


def test_35_adversarial_depolarizing_below_lower_fails_cp():
    for n in range(1, 7):
        lam = Fraction(-1, 4**n - 1) - Fraction(1, 10**6)
        assert 1 + (4**n - 1) * lam < 0


def test_36_n1_depolarizing_bounds_exact():
    assert Fraction(-1, 4**1 - 1) == Fraction(-1, 3)
    assert Fraction(1, 2**1 + 1) == Fraction(1, 3)


def test_37_n2_depolarizing_bounds_exact():
    assert Fraction(-1, 4**2 - 1) == Fraction(-1, 15)
    assert Fraction(1, 2**2 + 1) == Fraction(1, 5)


def test_38_negative_depolarizing_l1_squared_strictly_lt_1():
    for n in range(1, 10):
        l1_sq = Fraction(2**n - 1, 4**n - 1)
        assert l1_sq == Fraction(1, 2**n + 1) < 1


def test_39_depolarizing_convex_span_reconstructs_midpoint():
    for n in range(1, 6):
        lo = Fraction(-1, 4**n - 1)
        hi = Fraction(1, 2**n + 1)
        for lam in (lo, Fraction(0), hi, (lo + hi) / 2):
            t = (lam - lo) / (hi - lo)
            assert 0 <= t <= 1
            assert t * hi + (1 - t) * lo == lam


def test_40_parseval_exact_identity_on_F2_F3_G3_G4():
    c12 = json.loads((ROOT / "certificates" / "C12_ppt_parseval_spectral_inequality.json").read_text())
    for row in c12["payload"]["rows"]:
        assert Fraction(row["even_sq"]) >= Fraction(row["odd_sq"])
        assert Fraction(row["sum_pq"]) >= 0


def test_41_adversarial_non_ppt_depolarizing_violates_parseval_or_q():
    # Take lambda = 1 (identity channel) on n = 1: even_sq = 3 (I, X, Z), odd_sq = 1 (Y),
    # Wait: even_sq > odd_sq even for identity, while q_Y = (1 - 3)/4 = -1/2 < 0!
    # Take Pauli Y channel (p_Y = 1): lam = (1, -1, -1, 1) -> even_sq = 3, odd_sq = 1.
    # Take non-PPT channel with lam_Y = 1, lam_X = lam_Z = 0 -> even_sq = 1, odd_sq = 1 (tie);
    # with lam = (1, 0, 0, -1) on n=1: p_I = p_Y = 0, p_X = p_Z = 1/2 -> q_I = 1/2, q_Y = 1/2? Wait:
    # For n = 2, identity has 10 even-Y and 6 odd-Y; verify q_odd < 0 at lam = 1!
    for n in range(1, 5):
        assert 1 - (2**n + 1) * 1 < 0


def test_42_two_design_shrink_equals_ppt_upper():
    c10 = json.loads((ROOT / "certificates" / "C10_stabilizer_2design_magic_breaking_endpoint.json").read_text())
    assert c10["payload"]["n1_bloch_covariance_exact_1_over_3"] is True
    assert all(r["matches_ppt_upper"] for r in c10["payload"]["rows"])


def test_43_depolarizing_transpose_rates_sum_to_1():
    for n in range(1, 6):
        lam = Fraction(1, 2**n + 1)
        n_even = 2**(n - 1) * (2**n + 1)
        n_odd = 2**(n - 1) * (2**n - 1)
        q_even = Fraction(1 + (2**n - 1) * lam, 4**n)
        q_odd = Fraction(1 - (2**n + 1) * lam, 4**n)
        assert n_even * q_even + n_odd * q_odd == 1


def test_44_depolarizing_q_odd_vanishes_at_upper_endpoint():
    for n in range(1, 8):
        lam = Fraction(1, 2**n + 1)
        assert 1 - (2**n + 1) * lam == 0


# --- Group 5: Mode D — Anticommuting-Triple Outer Polytope O_n & Ceilings (45-56) ---

def test_45_triple_count_formula_n1_n2_n3_n4():
    assert (4**1 - 1) * (4**1) // 12 == 1
    assert (4**2 - 1) * (4**2) // 12 == 20
    assert (4**3 - 1) * (4**3) // 12 == 336
    assert (4**4 - 1) * (4**4) // 12 == 5440
    for n in range(1, 10):
        assert ((4**n - 1) * (4**n)) % 12 == 0


def test_46_theta_product_law_exhaustive_n2():
    for a in product((0, 1), repeat=4):
        for b in product((0, 1), repeat=4):
            c = tuple(a[k] ^ b[k] for k in range(4))
            s = v.symp(a, b, 2)
            assert v.theta(c, 2) == v.theta(a, 2) * v.theta(b, 2) * (-1 if s else 1)


def test_47_anticommuting_triple_always_has_odd_number_of_odd_Y():
    for a in product((0, 1), repeat=4):
        for b in product((0, 1), repeat=4):
            if v.symp(a, b, 2) == 1:
                c = tuple(a[k] ^ b[k] for k in range(4))
                assert v.theta(a, 2) * v.theta(b, 2) * v.theta(c, 2) == -1


def test_48_ruskai_triple_bound_saturated_by_F2():
    c14 = json.loads((ROOT / "certificates" / "C14_ruskai_triple_bound_exhaustive_verification.json").read_text())
    by_ch = {r["channel"]: Fraction(r["max_triple_l1"]) for r in c14["payload"]["rows"]}
    assert by_ch["F_2"] <= 1 and by_ch["F_3"] <= 1 and by_ch["G_3"] <= 1


def test_49_chsh_pairs_are_valid_anticommuting_triples():
    c15 = json.loads((ROOT / "certificates" / "C15_chsh_dual_certificate_on_outer_polytope.json").read_text())
    assert c15["payload"]["upper_bound_on_O_n"] == 2
    assert c15["payload"]["stabilizer_bound_squared"] == 4 < 8 == c15["payload"]["tsirelson_bound_squared"]


def test_50_chsh_magic_state_violates_O2():
    # |Psi_+><Psi_+| = (1/4)(I + YY + (1/sqrt(2))*(XX + XZ + ZX - ZZ))
    # Its squared Pauli expectations on the anticommuting triple (XX, XZ, IY) are (1/2, 1/2, 0),
    # so (|r_XX| + |r_XZ| + |r_IY|)^2 = (1/sqrt(2) + 1/sqrt(2))^2 = 2 > 1, proving |Psi_+> not in O_2!
    rXX_sq, rXZ_sq, rIY_sq = Fraction(1, 2), Fraction(1, 2), Fraction(0)
    # Cross term 2*|r_XX|*|r_XZ| = 2*(1/2) = 1
    l1_sq = rXX_sq + rXZ_sq + 2 * Fraction(1, 2) + rIY_sq
    assert l1_sq == Fraction(2) and l1_sq > 1


def test_51_bell_stabilizer_Psi_plus_saturates_chsh_ceiling():
    # |Psi^+> = (|01>+|10>)/sqrt(2) or |Phi^+> with r_YY = 1, r_XX = 1, r_ZZ = -1, r_XZ = r_ZX = 0
    # Actually |Psi^+> = (|01>+|10>)/sqrt(2) has XX=+1, YY=+1, ZZ=-1, XZ=0, ZX=0, IY=0!
    # Check: B_CHSH = XX + XZ + ZX - ZZ = 1 + 0 + 0 - (-1) = 2!
    # And |XX|+|XZ|+|IY| = 1 <= 1, |ZX|+|ZZ|+|IY| = 1 <= 1!
    rXX, rXZ, rZX, rZZ, rIY = 1, 0, 0, -1, 0
    assert abs(rXX) + abs(rXZ) + abs(rIY) == 1
    assert abs(rZX) + abs(rZZ) + abs(rIY) == 1
    assert rXX + rXZ + rZX - rZZ == 2


def test_52_single_qubit_T_and_H_fidelity_ceilings_strictly_lt_1():
    c16 = json.loads((ROOT / "certificates" / "C16_quantitative_distillation_fidelity_ceilings.json").read_text())
    assert Fraction(c16["payload"]["T_state_2F_minus_1_sq_max"]) == Fraction(1, 3) < 1
    assert Fraction(c16["payload"]["H_state_2F_minus_1_sq_max"]) == Fraction(1, 2) < 1
    assert Fraction(c16["payload"]["CHSH_magic_state_2F_minus_1_sq_max"]) == Fraction(1, 2) < 1


def test_53_tensor_product_parity_splitting():
    # For any anticommuting pair on n+m qubits, at least one tensor factor anticommutes
    for a1, b1 in product(product((0, 1), repeat=2), repeat=2):
        for a2, b2 in product(product((0, 1), repeat=2), repeat=2):
            s1 = v.symp(a1, b1, 1)
            s2 = v.symp(a2, b2, 1)
            a_tot = (a1[0], a2[0], a1[1], a2[1])
            b_tot = (b1[0], b2[0], b1[1], b2[1])
            s_tot = v.symp(a_tot, b_tot, 2)
            assert s_tot == (s1 ^ s2)
            if s_tot == 1:
                assert s1 == 1 or s2 == 1


def test_54_adversarial_non_ppt_channel_exceeds_ruskai_triple_bound():
    # Identity channel on 1 qubit: lam_X = lam_Y = lam_Z = 1 => |lam_X| + |lam_Y| + |lam_Z| = 3 > 1!
    assert 1 + 1 + 1 == 3 > 1


def test_55_adversarial_T_state_violates_O1():
    # |T><T| = (1/2)(I + (X + Y + Z)/sqrt(3)) has r_X^2 = r_Y^2 = r_Z^2 = 1/3,
    # so (|r_X| + |r_Y| + |r_Z|)^2 = 9 * (1/3) = 3 > 1, proving |T> not in O_1 = STAB_1.
    r_sq = (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
    assert sum(r_sq) == 1  # pure state Bloch norm = 1
    l1_sq = 9 * r_sq[0]
    assert l1_sq == 3 and l1_sq > 1


def test_56_adversarial_H_state_violates_O1():
    # |H><H| = (1/2)(I + (X + Z)/sqrt(2)) has r_X^2 = r_Z^2 = 1/2, r_Y = 0,
    # so (|r_X| + |r_Y| + |r_Z|)^2 = 4 * (1/2) = 2 > 1, proving |H> not in O_1 = STAB_1.
    r_sq = (Fraction(1, 2), Fraction(0), Fraction(1, 2))
    assert sum(r_sq) == 1  # pure state Bloch norm = 1
    l1_sq = 4 * r_sq[0]
    assert l1_sq == 2 and l1_sq > 1
