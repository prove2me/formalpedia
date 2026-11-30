-- Prove2me | solution 1 for UpperTheory.Esk.DiagonalTermsContribution.diagz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:33:22.235063+00:00
-- url     : https://prove2.me/submissions/dc65e3c3-4072-483a-9b60-cfcfbc1cf8da

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_12.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTermsContributionProof
import Theorems.hex_7b.hex_78.Thm_UpperTheory_Esk_DiagonalTermsContribution_diag_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.DiagonalTermsContribution
open UpperTheory.Esk
namespace UpperTheory.Esk.DiagonalTermsContribution
theorem _root_.solution (g : GL (Fin 2) ℝ) (h : 4 * (g : Matrix (Fin 2) (Fin 2) ℝ).det < (g : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2) :
    ∃ g0 : GL (Fin 2) ℝ, (g0⁻¹ * g * g0) 0 1 = 0 ∧ (g0⁻¹ * g * g0) 1 0 = 0 ∧ (g0⁻¹ * g * g0) 0 0 ≠ (g0⁻¹ * g * g0) 1 1 := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two] at h
  by_cases hb : g 0 1 = 0
  · have hne : g 0 0 ≠ g 1 1 := by
      intro e; rw [e, hb] at h; nlinarith
    refine diag_of g !![g 0 0 - g 1 1, 0; g 1 0, 1] !![g 0 0, 0; 0, g 1 1] ?_ ?_ (by simp) (by simp) (by simpa using hne)
    · rw [Matrix.det_fin_two_of]; intro e; apply hne; linear_combination e
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hb] <;> ring
  · have hΔ : 0 < (g 0 0 + g 1 1) ^ 2 - 4 * (g 0 0 * g 1 1 - g 0 1 * g 1 0) := by linarith
    set s := Real.sqrt ((g 0 0 + g 1 1) ^ 2 - 4 * (g 0 0 * g 1 1 - g 0 1 * g 1 0)) with hsd
    have hs : s ^ 2 = (g 0 0 + g 1 1) ^ 2 - 4 * (g 0 0 * g 1 1 - g 0 1 * g 1 0) := Real.sq_sqrt hΔ.le
    have hs0 : 0 < s := Real.sqrt_pos.2 hΔ
    refine diag_of g !![g 0 1, g 0 1; (g 0 0 + g 1 1 + s) / 2 - g 0 0, (g 0 0 + g 1 1 - s) / 2 - g 0 0]
      !![(g 0 0 + g 1 1 + s) / 2, 0; 0, (g 0 0 + g 1 1 - s) / 2] ?_ ?_ (by simp) (by simp) ?_
    · rw [Matrix.det_fin_two_of]; intro e
      have : g 0 1 * s = 0 := by linear_combination -e
      rcases mul_eq_zero.1 this with e' | e'
      · exact hb e'
      · exact hs0.ne' e'
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination (1/4 : ℝ) * hs | linear_combination (-1/4 : ℝ) * hs
    · simp; intro e; linarith
end UpperTheory.Esk.DiagonalTermsContribution
