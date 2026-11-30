-- Prove2me | solution 1 for GlobalTheory.AltCoeffPow.coeff_X_pow_mul_lin_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:40:19.633291+00:00
-- url     : https://prove2.me/submissions/11a61ceb-b1b8-4ab3-92e7-ba392768f804

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_e0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormula
import Theorems.hex_bf.hex_e8.Thm_GlobalTheory_AltCoeffPow_dv_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.AltCoeffPow
namespace GlobalTheory.AltCoeffPow
theorem _root_.solution {α : Type} [Fintype α] [DecidableEq α] (e : α →₀ ℕ) (a : α → ℝ)
    (x₀ : α) (m M : ℕ) (h : M + m = ∑ x, e x) :
    coeff e (X x₀ ^ m * (∑ x, a x • X x : MvPolynomial α ℝ) ^ M) =
      (M.factorial : ℝ) * ∏ x, dv (Finsupp.single x₀ m x) (e x) (a x) := by
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  split_ifs with hle
  · have hs : ∑ x, (e - Finsupp.single x₀ m) x = M := by
      have h1 : ∑ x, (e - Finsupp.single x₀ m) x + ∑ x, Finsupp.single x₀ m x = ∑ x, e x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finsupp.tsub_apply, Nat.sub_add_cancel (hle x)]
      have h2 : ∑ x, Finsupp.single x₀ m x = m := by
        simp [Finsupp.single_apply]
      omega
    rw [one_mul, coeff_linearCombination_X_pow_of_fintype,
      Finsupp.sum_fintype _ _ (fun _ => rfl), if_pos hs,
      Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [Finset.prod_congr rfl (fun x _ => dv_of_le (hle x) (a x)), Finset.prod_mul_distrib,
      ← mul_assoc]
    congr 1
    have h1 := Nat.multinomial_spec Finset.univ (e - Finsupp.single x₀ m : α →₀ ℕ)
    rw [hs] at h1
    have h2 : (M.factorial : ℝ) = (∏ x, ((e x - Finsupp.single x₀ m x).factorial : ℝ)) *
        (Nat.multinomial Finset.univ (e - Finsupp.single x₀ m : α →₀ ℕ) : ℝ) := by
      rw [← h1]; simp [Finsupp.tsub_apply]
    have h3 : (∏ x, ((e x - Finsupp.single x₀ m x).factorial : ℝ)) ≠ 0 := by positivity
    rw [h2, Finset.prod_inv_distrib]
    field_simp
  · rw [Finsupp.single_le_iff, not_le] at hle
    rw [Finset.prod_eq_zero (Finset.mem_univ x₀), mul_zero]
    simp [dv, hle]
end GlobalTheory.AltCoeffPow
