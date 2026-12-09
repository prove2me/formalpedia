-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_8_2_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-08T22:43:42.193092+00:00
-- url     : https://prove2.me/submissions/99dc761d-810d-4758-83a7-30a763181324

import Definitions.hex_59.hex_17.Def_RamanujanLostNotebook_PartI_ch08_ch08P
import Definitions.hex_4a.hex_4b.Def_RamanujanLostNotebook_PartI_ch08_ch08PQ0
import Definitions.hex_60.hex_1d.Def_RamanujanLostNotebook_PartI_ch08_ch08Q
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_c8.hex_8b.Def_RNotes_PartI_Chapter08_Entry_8_2_2_Continuant
import Definitions.hex_9f.hex_15.Def_RNotes_PartI_Chapter08_Entry_8_3_1_EventualRegular
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_8_2_1`

Title: Three unmodified quotient limits.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Theorem 8.2.1, p. 208.
Follows from: only in part, from `RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.P_Q_limit_eps_minus_one`. a = 0 case of Entry 8.2.2, for w = omega only: `P_Q_limit_eps_minus_one`, `P_Q_limit_eps_zero`, `P_Q_limit_eps_one` (limits of P q N / Q q N at N = 3v, 3v+1, 3v+2 with limit `residueLimit q 0 epsilon`, hypothesis `Omega q 0 - omega^(epsilon-1) ≠ 0`); eventual Q_N ≠ 0 is `Entry_8_2_2_EventualRegularGeneral.Qa_eventually_ne` (needs all three Omega exclusions) or
`Entry_8_3_1_EventualRegular.eventually_regular` (a = 0, no extra hypotheses, stated as `RegularAt q omega N`). Confidence medium.
Difference: The node takes any primitive cube root w; rnote fixes omega = exp(2 pi i / 3); the case w = omega^2 would need a conjugation argument (rnote has `conj_*` lemmas but no conjugated entry theorem).
Difference: `Qa_eventually_ne` assumes all three Omega exclusions (epsilon = -1, 0, 1), while the node assumes only the one for its epsilon, so the first conjunct (eventual Q_N ≠ 0) is only partly covered for a single epsilon.
Difference: rnote's `h1 : qPochInf (omega*q) q ≠ 0` and `h2 : qPochInf q (q^3) ≠ 0` follow from ‖q‖ < 1 (`Entry_8_3_1_EventualRegular.product_hypotheses`) and are absent from the node.
Difference: Platform `ch08P q 0 N`, `ch08Q q 0 N` equal rnote's unmodified `P q N`, `Q q N`; the node's index `(3v + epsilon + 1).toNat` is rnote's 3v, 3v+1, 3v+2. The node's right side with R = (w^2 q;q)_∞/(w q;q)_∞ is rnote's `residueLimit q 0 epsilon` with `Omega q 0 = R` (`Omega_q_zero`).
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter08.Entry_8_2_2_Continuant
open RNotes.PartI.Chapter08.Entry_8_2_2 hiding qPochInf
open RNotes.PartI.Chapter08.Entry_8_2_2_Omega

private lemma qPochInf_eq (a q : ℂ) :
    qPochInf a q = RNotes.PartI.Chapter08.Entry_8_2_2.qPochInf a q := rfl

private lemma omega_ne_zero' : omega ≠ 0 := by
  intro hz
  have h := omega_cubed
  rw [hz] at h
  norm_num at h

private lemma ch08P_eq_fst (q : ℂ) (N : ℕ) : ch08P q 0 N = (ch08PQ0 q N).1 := by
  simp [ch08P, zero_mul, add_zero]

private lemma ch08Q_eq_snd (q : ℂ) (N : ℕ) : ch08Q q 0 N = (ch08PQ0 q N).2 := by
  simp [ch08Q, zero_mul, add_zero]

private lemma ch08P_zero (q : ℂ) (N : ℕ) : ch08P q 0 N = P q N := by
  induction N using Nat.twoStepInduction with
  | zero => simp [ch08P_eq_fst, ch08PQ0, P]
  | one => simp [ch08P_eq_fst, ch08PQ0, P]
  | more n hn hn1 =>
    rw [ch08P_eq_fst]
    change (1 + q ^ (n + 1)) * (ch08PQ0 q (n + 1)).1 - (ch08PQ0 q n).1 = P q (n + 2)
    rw [← ch08P_eq_fst q (n + 1), ← ch08P_eq_fst q n, hn, hn1, P_recurrence]

private lemma ch08Q_zero (q : ℂ) (N : ℕ) : ch08Q q 0 N = Q q N := by
  induction N using Nat.twoStepInduction with
  | zero => simp [ch08Q_eq_snd, ch08PQ0, Q]
  | one => simp [ch08Q_eq_snd, ch08PQ0, Q]
  | more n hn hn1 =>
    rw [ch08Q_eq_snd]
    change (1 + q ^ (n + 1)) * (ch08PQ0 q (n + 1)).2 - (ch08PQ0 q n).2 = Q q (n + 2)
    rw [← ch08Q_eq_snd q (n + 1), ← ch08Q_eq_snd q n, hn, hn1, Q_recurrence]

private lemma idx_neg_one (v : ℕ) : (3 * (v : ℤ) + (-1 : ℤ) + 1).toNat = 3 * v := by
  have h : (3 * (v : ℤ) + (-1 : ℤ) + 1) = ((3 * v : ℕ) : ℤ) := by push_cast; ring
  rw [h]
  exact Int.toNat_natCast _

private lemma idx_zero (v : ℕ) : (3 * (v : ℤ) + (0 : ℤ) + 1).toNat = 3 * v + 1 := by
  have h : (3 * (v : ℤ) + (0 : ℤ) + 1) = ((3 * v + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h]
  exact Int.toNat_natCast _

private lemma idx_one (v : ℕ) : (3 * (v : ℤ) + (1 : ℤ) + 1).toNat = 3 * v + 2 := by
  have h : (3 * (v : ℤ) + (1 : ℤ) + 1) = ((3 * v + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [h]
  exact Int.toNat_natCast _

private lemma omega_zpow_neg_two : omega ^ ((-1 : ℤ) - 1) = omega := by
  rw [show ((-1 : ℤ) - 1) = -2 by norm_num, zpow_neg, zpow_ofNat]
  exact inv_eq_of_mul_eq_one_right (by
    calc omega ^ 2 * omega = omega ^ 3 := by ring
      _ = 1 := omega_cubed)

private lemma omega_zpow_neg_one : omega ^ ((0 : ℤ) - 1) = omega ^ 2 := by
  rw [show ((0 : ℤ) - 1) = -1 by norm_num, zpow_neg, zpow_ofNat]
  exact inv_eq_of_mul_eq_one_right (by
    calc omega ^ 1 * omega ^ 2 = omega ^ 3 := by ring
      _ = 1 := omega_cubed)

private lemma omega_zpow_zero : omega ^ ((1 : ℤ) - 1) = 1 := by
  rw [show ((1 : ℤ) - 1) = 0 by norm_num, zpow_zero]

private lemma omega_pow_four : omega ^ 4 = omega := by
  calc omega ^ 4 = omega * omega ^ 3 := by ring
    _ = omega := by rw [omega_cubed, mul_one]

private lemma cube_root_eq (w : ℂ) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) :
    w = omega ∨ w = omega ^ 2 := by
  have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by
    linear_combination hw
  have h2 : w ^ 2 + w + 1 = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exfalso
      apply hw1
      exact sub_eq_zero.mp h
    · exact h
  have hωsum : omega + omega ^ 2 = -1 := by
    have h := omega_squared_add_omega_add_one
    linear_combination h
  have hωprod : omega * omega ^ 2 = 1 := by
    calc omega * omega ^ 2 = omega ^ 3 := by ring
      _ = 1 := omega_cubed
  have hfac2 : (w - omega) * (w - omega ^ 2) = 0 := by
    have h : (w - omega) * (w - omega ^ 2) = w ^ 2 + w + 1 := by
      linear_combination (-w) * hωsum + hωprod
    rw [h, h2]
  rcases mul_eq_zero.mp hfac2 with h | h
  · left; exact sub_eq_zero.mp h
  · right; exact sub_eq_zero.mp h

private lemma den_ne_zero_of_rho (q : ℂ) (hq : ‖q‖ < 1) (ρ : ℂ)
    (h : ρ * Omega q 0 - omega ≠ 0) :
    (V sVal q 1 - V sVal q 0) * ρ + (U rVal q 0 - U rVal q 1) ≠ 0 := by
  set A : ℂ := qPochInf (omega * q) q with hAdef
  set B : ℂ := qPochInf (q ^ 2) (q ^ 3) with hBdef
  set C : ℂ := qPochInf q (q ^ 3) with hCdef
  set A' : ℂ := qPochInf (omega ^ 2 * q) q with hA'def
  have hprod := RNotes.PartI.Chapter08.Entry_8_3_1_EventualRegular.product_hypotheses q hq
  have hA : A ≠ 0 := by rw [hAdef]; exact hprod.1
  have hC : C ≠ 0 := by rw [hCdef]; exact hprod.2
  have hωne : omega ≠ 0 := omega_ne_zero'
  have hU0 : U rVal q 0 = A * B := by
    simp only [U, hAdef, hBdef, pow_zero]
    rw [confluentF_rVal_one q hq]
    simp only [qPochInf_eq]
    ring
  have hV0 : V sVal q 0 = A' * B := by
    simp only [V, hA'def, hBdef, pow_zero]
    rw [confluentF_sVal_one q hq]
    simp only [qPochInf_eq]
    ring
  have hU1 : U rVal q 1 = rVal * (-omega * A * C - omega ^ 2 * A * B) := by
    simp only [U, hAdef, hBdef, hCdef, pow_one]
    rw [confluentF_rVal_q q hq]
    simp only [qPochInf_eq]
  have hV1 : V sVal q 1 = sVal * (-omega ^ 2 * A' * C - omega * A' * B) := by
    simp only [V, hA'def, hBdef, hCdef, pow_one]
    rw [confluentF_sVal_q q hq]
    simp only [qPochInf_eq]
  have hΩ : A' / A = Omega q 0 := by
    rw [hA'def, hAdef, Omega_q_zero]
    simp only [qPochInf_eq]
  rw [hU0, hV0, hU1, hV1]
  simp only [rVal, sVal]
  rw [den_eq_alg omega A A' B C ρ omega_cubed hA]
  rw [mul_div_assoc, hΩ]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hωne hC) hA) h

private lemma Q_eventually_ne_of_ratio (q : ℂ) (hq : ‖q‖ < 1)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (ρ : ℂ) (hratio : Tendsto (fun v => U rVal q (N v) / V sVal q (N v)) atTop (nhds ρ))
    (hden : (V sVal q 1 - V sVal q 0) * ρ + (U rVal q 0 - U rVal q 1) ≠ 0) :
    ∀ᶠ v : ℕ in atTop, Q q (N v) ≠ 0 := by
  have hV : Tendsto (fun v => V sVal q (N v) / sVal ^ (N v)) atTop (nhds 1) := by
    have h := (Vt_div_pow_tendsto q 0 hq).comp hN
    simpa only [Function.comp_def, Vt, zero_mul, add_zero, mul_zero] using h
  have hVne : ∀ᶠ v : ℕ in atTop, V sVal q (N v) ≠ 0 := by
    filter_upwards [hV.eventually_ne (by norm_num : (1 : ℂ) ≠ 0)] with v hv h0
    exact hv (by simp [h0])
  have hsecond : ∀ᶠ v : ℕ in atTop,
      (V sVal q 1 - V sVal q 0) * (U rVal q (N v) / V sVal q (N v)) +
        (U rVal q 0 - U rVal q 1) ≠ 0 :=
    ((tendsto_const_nhds.mul hratio).add tendsto_const_nhds).eventually_ne hden
  filter_upwards [hVne, hsecond] with v hv1 hv2
  rw [Q_basis q hq (N v)]
  intro hzero
  apply hv2
  have hden' : sVal - rVal ≠ 0 := sub_ne_zero.mpr (Ne.symm rVal_ne_sVal)
  have hnum : (V sVal q 1 - V sVal q 0) * U rVal q (N v) +
      (U rVal q 0 - U rVal q 1) * V sVal q (N v) = 0 := by
    rcases div_eq_zero_iff.mp hzero with h | h
    · exact h
    · exact absurd h hden'
  have hfactor : (V sVal q 1 - V sVal q 0) * U rVal q (N v) +
      (U rVal q 0 - U rVal q 1) * V sVal q (N v) =
      V sVal q (N v) * ((V sVal q 1 - V sVal q 0) *
        (U rVal q (N v) / V sVal q (N v)) + (U rVal q 0 - U rVal q 1)) := by
    field_simp [hv1]
  rw [hfactor] at hnum
  exact (mul_eq_zero.mp hnum).resolve_left hv1

private lemma tendsto_three_mul_add (j : ℕ) : Tendsto (fun v : ℕ => 3 * v + j) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨b, fun v _ => by omega⟩

private lemma theorem_8_2_1_omega (q : ℂ) (hq : ‖q‖ < 1) (epsilon : ℤ)
    (he : epsilon = -1 ∨ epsilon = 0 ∨ epsilon = 1)
    (hregular : qPochInf (omega ^ 2 * q) q / qPochInf (omega * q) q - omega ^ (epsilon - 1) ≠ 0) :
    (∀ᶠ v : ℕ in Filter.atTop, ch08Q q 0 (3 * (v : ℤ) + epsilon + 1).toNat ≠ 0) ∧
    Filter.Tendsto (fun v : ℕ => ch08P q 0 (3 * (v : ℤ) + epsilon + 1).toNat /
        ch08Q q 0 (3 * (v : ℤ) + epsilon + 1).toNat)
      Filter.atTop (nhds (-omega ^ 2 *
        (qPochInf (omega ^ 2 * q) q / qPochInf (omega * q) q - omega ^ (epsilon + 1)) /
        (qPochInf (omega ^ 2 * q) q / qPochInf (omega * q) q - omega ^ (epsilon - 1)) *
        qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3))) := by
  have hprod := RNotes.PartI.Chapter08.Entry_8_3_1_EventualRegular.product_hypotheses q hq
  have hA : qPochInf (omega * q) q ≠ 0 := hprod.1
  have hC : qPochInf q (q ^ 3) ≠ 0 := hprod.2
  rcases he with rfl | rfl | rfl
  · -- epsilon = -1
    have hreg : Omega q 0 - omega ^ ((-1 : ℤ) - 1) ≠ 0 := by
      simpa only [Omega_q_zero, qPochInf_eq] using hregular
    have hreg' : Omega q 0 - omega ≠ 0 := by simpa only [omega_zpow_neg_two] using hreg
    constructor
    · have hden : (V sVal q 1 - V sVal q 0) * 1 + (U rVal q 0 - U rVal q 1) ≠ 0 :=
        den_ne_zero_of_rho q hq 1 (by simpa using hreg')
      have hQ := Q_eventually_ne_of_ratio q hq (fun v => 3 * v) tendsto_three_mul 1
        (UV_ratio_3v q hq) hden
      simpa only [idx_neg_one, ch08Q_zero] using hQ
    · have hlim := P_Q_limit_eps_minus_one q hq hA hC hreg
      have hRHS : -omega ^ 2 *
          (qPochInf (omega ^ 2 * q) q / qPochInf (omega * q) q - omega ^ ((-1 : ℤ) + 1)) /
          (qPochInf (omega ^ 2 * q) q / qPochInf (omega * q) q - omega ^ ((-1 : ℤ) - 1)) *
            qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3) = residueLimit q 0 (-1) := by
        rw [residueLimit, Omega_q_zero]
        simp only [qPochInf_eq]
      rw [hRHS]
      simpa only [idx_neg_one, ch08P_zero, ch08Q_zero] using hlim
  · -- epsilon = 0
    have hreg : Omega q 0 - omega ^ ((0 : ℤ) - 1) ≠ 0 := by
      simpa only [Omega_q_zero, qPochInf_eq] using hregular
    have hreg' : Omega q 0 - omega ^ 2 ≠ 0 := by simpa only [omega_zpow_neg_one] using hreg
    have hdenarg : omega ^ 2 * Omega q 0 - omega ≠ 0 := by
      have hfac : omega ^ 2 * Omega q 0 - omega = omega ^ 2 * (Omega q 0 - omega ^ 2) := by
        linear_combination omega_pow_four
      rw [hfac]
      exact mul_ne_zero (pow_ne_zero 2 omega_ne_zero') hreg'
    constructor
    · have hden : (V sVal q 1 - V sVal q 0) * omega ^ 2 + (U rVal q 0 - U rVal q 1) ≠ 0 :=
        den_ne_zero_of_rho q hq (omega ^ 2) hdenarg
      have hQ := Q_eventually_ne_of_ratio q hq (fun v => 3 * v + 1)
        (tendsto_three_mul_add 1) (omega ^ 2) (UV_ratio_3v_plus_1 q hq) hden
      simpa only [idx_zero, ch08Q_zero] using hQ
    · have hlim := P_Q_limit_eps_zero q hq hA hC hreg
      have hRHS : -omega ^ 2 *
          (qPochInf (omega ^ 2 * q) q / qPochInf (omega * q) q - omega ^ ((0 : ℤ) + 1)) /
          (qPochInf (omega ^ 2 * q) q / qPochInf (omega * q) q - omega ^ ((0 : ℤ) - 1)) *
            qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3) = residueLimit q 0 0 := by
        rw [residueLimit, Omega_q_zero]
        simp only [qPochInf_eq]
      rw [hRHS]
      simpa only [idx_zero, ch08P_zero, ch08Q_zero] using hlim
  · -- epsilon = 1
    have hreg : Omega q 0 - omega ^ ((1 : ℤ) - 1) ≠ 0 := by
      simpa only [Omega_q_zero, qPochInf_eq] using hregular
    have hreg' : Omega q 0 - 1 ≠ 0 := by simpa only [omega_zpow_zero] using hreg
    have hdenarg : omega * Omega q 0 - omega ≠ 0 := by
      have hfac : omega * Omega q 0 - omega = omega * (Omega q 0 - 1) := by ring
      rw [hfac]
      exact mul_ne_zero omega_ne_zero' hreg'
    constructor
    · have hden : (V sVal q 1 - V sVal q 0) * omega + (U rVal q 0 - U rVal q 1) ≠ 0 :=
        den_ne_zero_of_rho q hq omega hdenarg
      have hQ := Q_eventually_ne_of_ratio q hq (fun v => 3 * v + 2)
        (tendsto_three_mul_add 2) omega (UV_ratio_3v_plus_2 q hq) hden
      simpa only [idx_one, ch08Q_zero] using hQ
    · have hlim := P_Q_limit_eps_one q hq hA hC hreg
      have hRHS : -omega ^ 2 *
          (qPochInf (omega ^ 2 * q) q / qPochInf (omega * q) q - omega ^ ((1 : ℤ) + 1)) /
          (qPochInf (omega ^ 2 * q) q / qPochInf (omega * q) q - omega ^ ((1 : ℤ) - 1)) *
            qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3) = residueLimit q 0 1 := by
        rw [residueLimit, Omega_q_zero]
        simp only [qPochInf_eq]
      rw [hRHS]
      simpa only [idx_one, ch08P_zero, ch08Q_zero] using hlim

private lemma omega_sq_sq : (omega ^ 2) ^ 2 = omega := by
  rw [← pow_mul, show 2 * 2 = 4 by norm_num, omega_pow_four]

private lemma ratio_omega_sq (q : ℂ) :
    qPochInf ((omega ^ 2) ^ 2 * q) q / qPochInf (omega ^ 2 * q) q =
      (qPochInf (omega ^ 2 * q) q / qPochInf (omega * q) q)⁻¹ := by
  rw [omega_sq_sq, inv_div]

private lemma omega_sq_zpow_neg_two : (omega ^ 2) ^ ((-1 : ℤ) - 1) = omega ^ 2 := by
  rw [show ((-1 : ℤ) - 1) = -2 by norm_num, zpow_neg, zpow_ofNat, omega_sq_sq]
  exact inv_eq_of_mul_eq_one_right (by
    calc omega * omega ^ 2 = omega ^ 3 := by ring
      _ = 1 := omega_cubed)

private lemma omega_sq_zpow_neg_one : (omega ^ 2) ^ ((0 : ℤ) - 1) = omega := by
  rw [show ((0 : ℤ) - 1) = -1 by norm_num, zpow_neg, zpow_ofNat]
  exact inv_eq_of_mul_eq_one_right (by
    calc (omega ^ 2) ^ 1 * omega = omega ^ 3 := by rw [pow_one]; ring
      _ = 1 := omega_cubed)

private lemma omega_sq_zpow_zero : (omega ^ 2) ^ ((1 : ℤ) - 1) = 1 := by
  rw [show ((1 : ℤ) - 1) = 0 by norm_num, zpow_zero]

private lemma omega_sq_zpow_add_one_neg_one : (omega ^ 2) ^ ((-1 : ℤ) + 1) = 1 := by
  rw [show ((-1 : ℤ) + 1) = 0 by norm_num, zpow_zero]

private lemma omega_sq_zpow_add_one_zero : (omega ^ 2) ^ ((0 : ℤ) + 1) = omega ^ 2 := by
  rw [show ((0 : ℤ) + 1) = 1 by norm_num, zpow_ofNat, pow_one]

private lemma omega_sq_zpow_add_one_one : (omega ^ 2) ^ ((1 : ℤ) + 1) = omega := by
  rw [show ((1 : ℤ) + 1) = 2 by norm_num, zpow_ofNat, omega_sq_sq]

private lemma omega_zpow_add_one_neg_one : omega ^ ((-1 : ℤ) + 1) = 1 := by
  rw [show ((-1 : ℤ) + 1) = 0 by norm_num, zpow_zero]

private lemma omega_zpow_add_one_zero : omega ^ ((0 : ℤ) + 1) = omega := by
  rw [show ((0 : ℤ) + 1) = 1 by norm_num, zpow_ofNat, pow_one]

private lemma omega_zpow_add_one_one : omega ^ ((1 : ℤ) + 1) = omega ^ 2 := by
  rw [show ((1 : ℤ) + 1) = 2 by norm_num, zpow_ofNat]

private lemma hyp_conj_neg_one (R : ℂ) (hR : R ≠ 0)
    (h : R⁻¹ - omega ^ 2 ≠ 0) : R - omega ≠ 0 := by
  intro hzero
  apply h
  rw [inv_eq_one_div]
  field_simp [hR]
  have hkey : 1 - R * omega ^ 2 = -omega ^ 2 * (R - omega) := by
    linear_combination (-1 : ℂ) * omega_cubed
  rw [hkey, hzero]
  ring

private lemma hyp_conj_zero (R : ℂ) (hR : R ≠ 0)
    (h : R⁻¹ - omega ≠ 0) : R - omega ^ 2 ≠ 0 := by
  intro hzero
  apply h
  rw [inv_eq_one_div]
  field_simp [hR]
  have hkey : 1 - R * omega = -omega * (R - omega ^ 2) := by
    linear_combination (-1 : ℂ) * omega_cubed
  rw [hkey, hzero]
  ring

private lemma hyp_conj_one (R : ℂ) (hR : R ≠ 0)
    (h : R⁻¹ - 1 ≠ 0) : R - 1 ≠ 0 := by
  intro hzero
  apply h
  rw [inv_eq_one_div]
  field_simp [hR]
  linear_combination (-1 : ℂ) * hzero

private lemma conj_rhs_neg_one (R : ℂ) (hR : R ≠ 0) (hRω : R - omega ≠ 0) :
    -omega * (R⁻¹ - 1) / (R⁻¹ - omega ^ 2) = -omega ^ 2 * (R - 1) / (R - omega) := by
  have hω3 : omega ^ 3 = 1 := omega_cubed
  have hRS : R * R⁻¹ = 1 := mul_inv_cancel₀ hR
  have hden : R⁻¹ - omega ^ 2 ≠ 0 := by
    intro h
    apply hRω
    linear_combination (-omega * R) * h + omega * hRS - R * hω3
  rw [div_eq_div_iff hden hRω]
  linear_combination (omega ^ 2 - omega) * hRS - (R - 1) * omega * hω3

private lemma conj_rhs_zero (R : ℂ) (hR : R ≠ 0) (hRω : R - omega ^ 2 ≠ 0) :
    -omega * (R⁻¹ - omega ^ 2) / (R⁻¹ - omega) =
      -omega ^ 2 * (R - omega) / (R - omega ^ 2) := by
  have hω3 : omega ^ 3 = 1 := omega_cubed
  have hRS : R * R⁻¹ = 1 := mul_inv_cancel₀ hR
  have hden : R⁻¹ - omega ≠ 0 := by
    intro h
    apply hRω
    linear_combination (-omega ^ 2 * R) * h + omega ^ 2 * hRS - R * hω3
  rw [div_eq_div_iff hden hRω]
  linear_combination (omega ^ 2 - omega) * hRS + (omega - omega ^ 2) * hω3

private lemma conj_rhs_one (R : ℂ) (hR : R ≠ 0) (hR1 : R - 1 ≠ 0) :
    -omega * (R⁻¹ - omega) / (R⁻¹ - 1) =
      -omega ^ 2 * (R - omega ^ 2) / (R - 1) := by
  have hω3 : omega ^ 3 = 1 := omega_cubed
  have hRS : R * R⁻¹ = 1 := mul_inv_cancel₀ hR
  have hden : R⁻¹ - 1 ≠ 0 := by
    intro h
    apply hR1
    linear_combination (-R) * h + hRS
  rw [div_eq_div_iff hden hR1]
  linear_combination (omega ^ 2 - omega) * hRS - (R⁻¹ - 1) * omega * hω3

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter08.Entry_8_2_2_Continuant
open RNotes.PartI.Chapter08.Entry_8_2_2 hiding qPochInf
open RNotes.PartI.Chapter08.Entry_8_2_2_Omega
theorem solution (q w : ℂ) (hq : ‖q‖ < 1) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) (epsilon : ℤ) (he : epsilon = -1 ∨ epsilon = 0 ∨ epsilon = 1) (hregular : qPochInf (w ^ 2 * q) q / qPochInf (w * q) q - w ^ (epsilon - 1) ≠ 0) :
    (∀ᶠ v : ℕ in Filter.atTop, ch08Q q 0 (3 * (v : ℤ) + epsilon + 1).toNat ≠ 0) ∧
    Filter.Tendsto (fun v : ℕ => ch08P q 0 (3 * (v : ℤ) + epsilon + 1).toNat / ch08Q q 0 (3 * (v : ℤ) + epsilon + 1).toNat)
      Filter.atTop (nhds (-w ^ 2 * (qPochInf (w ^ 2 * q) q / qPochInf (w * q) q - w ^ (epsilon + 1)) /
        (qPochInf (w ^ 2 * q) q / qPochInf (w * q) q - w ^ (epsilon - 1)) * qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3))) := by
  obtain hwom | hwom2 := cube_root_eq w hw hw1
  · subst w
    exact theorem_8_2_1_omega q hq epsilon he hregular
  · subst w
    have hprod := RNotes.PartI.Chapter08.Entry_8_3_1_EventualRegular.product_hypotheses q hq
    have hRne : qPochInf (omega ^ 2 * q) q / qPochInf (omega * q) q ≠ 0 := by
      apply div_ne_zero
      · have hq2 : ‖omega ^ 2 * q‖ < 1 := by
          rw [norm_mul, norm_pow, omega_norm_one, one_pow, one_mul]
          exact hq
        change RNotes.qPochhammerInfinity (omega ^ 2 * q) q ≠ 0
        exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (omega ^ 2 * q) q hq2 hq
      · exact hprod.1
    have hreg : qPochInf (omega ^ 2 * q) q / qPochInf (omega * q) q -
        omega ^ (epsilon - 1) ≠ 0 := by
      rw [ratio_omega_sq] at hregular
      rcases he with rfl | rfl | rfl
      · rw [omega_sq_zpow_neg_two] at hregular
        rw [omega_zpow_neg_two]
        exact hyp_conj_neg_one _ hRne hregular
      · rw [omega_sq_zpow_neg_one] at hregular
        rw [omega_zpow_neg_one]
        exact hyp_conj_zero _ hRne hregular
      · rw [omega_sq_zpow_zero] at hregular
        rw [omega_zpow_zero]
        exact hyp_conj_one _ hRne hregular
    set Rw : ℂ := qPochInf ((omega ^ 2) ^ 2 * q) q / qPochInf ((omega ^ 2) * q) q with hRwdef
    set R : ℂ := qPochInf (omega ^ 2 * q) q / qPochInf (omega * q) q with hRdef
    have hR : Rw = R⁻¹ := by
      rw [hRwdef, hRdef, omega_sq_sq, inv_div]
    have hmain := theorem_8_2_1_omega q hq epsilon he (by simpa only [hRdef] using hreg)
    rcases he with rfl | rfl | rfl
    · have hRω : R - omega ≠ 0 := by simpa only [omega_zpow_neg_two] using hreg
      have hcore : -(omega ^ 2) ^ 2 *
          (Rw - (omega ^ 2) ^ ((-1 : ℤ) + 1)) / (Rw - (omega ^ 2) ^ ((-1 : ℤ) - 1)) =
          -omega ^ 2 * (R - omega ^ ((-1 : ℤ) + 1)) / (R - omega ^ ((-1 : ℤ) - 1)) := by
        rw [omega_sq_sq, omega_sq_zpow_add_one_neg_one, omega_sq_zpow_neg_two, hR,
          omega_zpow_add_one_neg_one, omega_zpow_neg_two]
        exact conj_rhs_neg_one R hRne hRω
      rw [hcore]
      simpa only [hRdef] using hmain
    · have hRω : R - omega ^ 2 ≠ 0 := by simpa only [omega_zpow_neg_one] using hreg
      have hcore : -(omega ^ 2) ^ 2 *
          (Rw - (omega ^ 2) ^ ((0 : ℤ) + 1)) / (Rw - (omega ^ 2) ^ ((0 : ℤ) - 1)) =
          -omega ^ 2 * (R - omega ^ ((0 : ℤ) + 1)) / (R - omega ^ ((0 : ℤ) - 1)) := by
        rw [omega_sq_sq, omega_sq_zpow_add_one_zero, omega_sq_zpow_neg_one, hR,
          omega_zpow_add_one_zero, omega_zpow_neg_one]
        exact conj_rhs_zero R hRne hRω
      rw [hcore]
      simpa only [hRdef] using hmain
    · have hRω : R - 1 ≠ 0 := by simpa only [omega_zpow_zero] using hreg
      have hcore : -(omega ^ 2) ^ 2 *
          (Rw - (omega ^ 2) ^ ((1 : ℤ) + 1)) / (Rw - (omega ^ 2) ^ ((1 : ℤ) - 1)) =
          -omega ^ 2 * (R - omega ^ ((1 : ℤ) + 1)) / (R - omega ^ ((1 : ℤ) - 1)) := by
        rw [omega_sq_sq, omega_sq_zpow_add_one_one, omega_sq_zpow_zero, hR,
          omega_zpow_add_one_one, omega_zpow_zero]
        exact conj_rhs_one R hRne hRω
      rw [hcore]
      simpa only [hRdef] using hmain
