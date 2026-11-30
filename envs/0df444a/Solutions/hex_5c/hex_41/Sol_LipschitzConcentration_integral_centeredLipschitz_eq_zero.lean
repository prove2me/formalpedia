-- Prove2me | solution 1 for LipschitzConcentration.integral_centeredLipschitz_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:17:47.289148+00:00
-- url     : https://prove2.me/submissions/c6685e19-cd2f-43ba-b4af-7f50fe340f77

import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Theorems.hex_29.hex_f0.Thm_LipschitzConcentration_lipschitz_integrable_stdGaussianPi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function
open LipschitzConcentration
variable {n : ℕ}
namespace LipschitzConcentration
theorem _root_.solution (f : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : LipschitzWith (Real.toNNReal L) f) :
    ∫ w, centeredLipschitz f w ∂(GaussianMeasure.stdGaussianPi n) = 0 := by
  haveI : IsProbabilityMeasure (GaussianMeasure.stdGaussianPi n) :=
    GaussianMeasure.stdGaussianPi_isProbabilityMeasure
  unfold centeredLipschitz
  rw [integral_sub (lipschitz_integrable_stdGaussianPi f L hL hf) (integrable_const _)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
end LipschitzConcentration
