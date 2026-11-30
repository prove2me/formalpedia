-- Prove2me | solution 1 for GlobalTheory.FlagHook.exists_hookR_eq_mul_detE_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:34:38.819734+00:00
-- url     : https://prove2.me/submissions/88960d8c-3d98-4e73-a48c-f36619e2b5ab

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookDeterminantRatioStatement
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookQuotientCoefficientBound
import Theorems.hex_ac.hex_52.Thm_GlobalTheory_FlagHook_detE_eq_C_mul_det_pow
import Theorems.hex_96.hex_1c.Thm_GlobalTheory_FlagHook_prod_factorial_hookRho_mul
import Theorems.hex_76.hex_9d.Thm_GlobalTheory_FlagHook_sum_coeff_le_eval_one
import Theorems.hex_92.hex_7b.Thm_GlobalTheory_T_hook_determinant_ratio


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook
namespace GlobalTheory.FlagHook
theorem _root_.solution : ∀ (N k : ℕ), 1 ≤ k → k ≤ N → ∃ rr : MvPolynomial (Fin N) ℝ, rr.IsHomogeneous k ∧ hookR N k = rr * detE (rho N) ∧ ∑ m ∈ rr.support, |rr.coeff m| ≤ 2 ^ (k - 1) / (k.factorial : ℝ) := by
  intro N k hk1 hkN
  classical
  have H : ∀ r : ℕ, ∃ S : MvPolynomial (Fin N) ℝ, r < k → (S.IsHomogeneous k ∧ (∀ m, 0 ≤ S.coeff m) ∧
      eval (fun _ => 1) S = ((N + k - r - 1).choose k * (k - 1).choose r : ℕ) ∧
      Matrix.det (Matrix.of fun i c : Fin N => (X i : MvPolynomial (Fin N) ℝ) ^ hookRho N k r c) =
        S * Matrix.det (Matrix.of fun i c : Fin N => (X i : MvPolynomial (Fin N) ℝ) ^ rho N c)) := by
    intro r
    by_cases hr : r < k
    · obtain ⟨S, hS⟩ := GlobalTheory.T.hook_determinant_ratio N k r hr hkN
      exact ⟨S, fun _ => hS⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose S hS using H
  set P0 : ℝ := ∏ c, ((rho N c).factorial : ℝ) with hP0
  set P : ℕ → ℝ := fun r => ∏ c, ((hookRho N k r c).factorial : ℝ) with hP
  have P0pos : 0 < P0 := Finset.prod_pos fun c _ => by positivity
  have Ppos : ∀ r, 0 < P r := fun r => Finset.prod_pos fun c _ => by positivity
  refine ⟨∑ r ∈ range k, C ((-1 : ℝ) ^ r * (P0 / P r)) * S r, ?_, ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun r hr => ?_
    exact (hS r (Finset.mem_range.1 hr)).1.C_mul _
  · unfold hookR
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [detE_eq_C_mul_det_pow, detE_eq_C_mul_det_pow, (hS r (Finset.mem_range.1 hr)).2.2.2]
    have : (C ((-1 : ℝ) ^ r) * C (P r)⁻¹ : MvPolynomial (Fin N) ℝ) =
        C ((-1 : ℝ) ^ r * (P0 / P r)) * C P0⁻¹ := by
      rw [← map_mul, ← map_mul]
      congr 1
      have := P0pos.ne'
      have := (Ppos r).ne'
      field_simp
    change C ((-1 : ℝ) ^ r) * (C (P r)⁻¹ * _) = C ((-1 : ℝ) ^ r * (P0 / P r)) * S r * (C P0⁻¹ * _)
    rw [← mul_assoc, this]
    ring
  · generalize (∑ r ∈ range k, C ((-1 : ℝ) ^ r * (P0 / P r)) * S r).support = s
    have key : ∀ r ∈ range k, P0 / P r * eval (fun _ => 1) (S r) =
        ((k - 1).choose r : ℝ) / (k.factorial : ℝ) := by
      intro r hr
      have hr' := Finset.mem_range.1 hr
      rw [(hS r hr').2.2.1]
      have h1 := prod_factorial_hookRho_mul N k r (by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (n := N + k - r - 1) (k := k) (by omega)
      rw [show N + k - r - 1 - k = N - 1 - r by omega] at h2
      rw [show N - 1 + (k - r) = N + k - r - 1 by omega, ← h2] at h1
      have h3 : P r * ((N - 1 - r).factorial : ℝ) =
          P0 * (((N + k - r - 1).choose k : ℝ) * (k.factorial : ℝ) * ((N - 1 - r).factorial : ℝ)) := by
        simp only [hP, hP0]
        exact_mod_cast h1
      have h4 : P r = P0 * (((N + k - r - 1).choose k : ℝ) * (k.factorial : ℝ)) := by
        have hf : ((N - 1 - r).factorial : ℝ) ≠ 0 := by positivity
        apply mul_right_cancel₀ hf
        rw [h3]; ring
      have h5 := (Ppos r).ne'
      have h6 : (k.factorial : ℝ) ≠ 0 := by positivity
      rw [div_mul_eq_mul_div, div_eq_div_iff h5 h6, h4]
      push_cast
      ring
    calc ∑ m ∈ s, |coeff m (∑ r ∈ range k, C ((-1 : ℝ) ^ r * (P0 / P r)) * S r)|
        ≤ ∑ m ∈ s, ∑ r ∈ range k, P0 / P r * coeff m (S r) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [coeff_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [coeff_C_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos (div_pos P0pos (Ppos r)),
            abs_of_nonneg ((hS r (Finset.mem_range.1 hr)).2.1 m)]
      _ = ∑ r ∈ range k, P0 / P r * ∑ m ∈ s, coeff m (S r) := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ ∑ r ∈ range k, P0 / P r * eval (fun _ => 1) (S r) := by
          refine Finset.sum_le_sum fun r hr => ?_
          exact mul_le_mul_of_nonneg_left
            (sum_coeff_le_eval_one _ (hS r (Finset.mem_range.1 hr)).2.1 s)
            (div_pos P0pos (Ppos r)).le
      _ = ∑ r ∈ range k, ((k - 1).choose r : ℝ) / (k.factorial : ℝ) := Finset.sum_congr rfl key
      _ = 2 ^ (k - 1) / (k.factorial : ℝ) := by
          rw [← Finset.sum_div]
          congr 1
          have := Nat.sum_range_choose (k - 1)
          rw [show k - 1 + 1 = k by omega] at this
          exact_mod_cast this
end GlobalTheory.FlagHook
