-- Prove2me | solution 1 for GlobalTheory.exists_lipschitz_eval_of_coeff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:42:03.187024+00:00
-- url     : https://prove2.me/submissions/5873d28b-7392-4627-be13-421ce0ebb0c6

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_92.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialLipschitzCoefficientBound
import Theorems.hex_40.hex_78.Thm_GlobalTheory_abs_monomial_sub_le_of_norm_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (σ : Type) [Fintype σ] [DecidableEq σ] (d : ℕ) :
    ∃ n : ℝ, 0 ≤ n ∧ ∀ (P : MvPolynomial σ ℝ) (c : ℝ) (a b : σ → ℝ), P.totalDegree ≤ d →
      (∀ m, |P.coeff m| ≤ c) → ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      |eval a P - eval b P| ≤ n * c * ‖a - b‖ := by
  classical
  let S : Finset (σ →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => d)
  refine ⟨(S.card : ℝ) * d, by positivity, fun P c a b hd hc ha hb => ?_⟩
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hdeg : ∀ m ∈ P.support, ∑ i, m i ≤ d := by
    intro m hm
    have := (le_totalDegree hm).trans hd
    rwa [Finsupp.sum_fintype _ _ (by simp)] at this
  have hsub : P.support ⊆ S := by
    intro m hm
    refine Finset.mem_Iic.2 fun i => ?_
    have : m i ≤ ∑ i, m i := Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    simpa using this.trans (hdeg m hm)
  rw [eval_eq', eval_eq', ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m ∈ P.support, |P.coeff m * ∏ i, a i ^ m i - P.coeff m * ∏ i, b i ^ m i|
      ≤ ∑ m ∈ P.support, c * ((d : ℝ) * ‖a - b‖) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [← mul_sub, abs_mul]
        refine mul_le_mul (hc m) ((abs_monomial_sub_le_of_norm_le_one m a b ha hb).trans ?_)
          (abs_nonneg _) hc0
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg m hm) (norm_nonneg _)
    _ = (P.support.card : ℝ) * (c * ((d : ℝ) * ‖a - b‖)) := by simp
    _ ≤ (S.card : ℝ) * (c * ((d : ℝ) * ‖a - b‖)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    _ = _ := by ring
end GlobalTheory
