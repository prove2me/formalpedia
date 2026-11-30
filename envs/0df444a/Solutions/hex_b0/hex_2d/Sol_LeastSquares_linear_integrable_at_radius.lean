-- Prove2me | solution 1 for LeastSquares.linear_integrable_at_radius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:20:51.943795+00:00
-- url     : https://prove2.me/submissions/166b8481-c81a-4a52-b6dd-4ee59ed5aa42

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
import Theorems.hex_c5.hex_ef.Thm_LeastSquares_localGaussianComplexity_integrand_integrable
import Theorems.hex_76.hex_02.Thm_LeastSquares_shiftedClass_eq_self_of_linear


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf_star : f_star ∈ linearPredictorClass d) :
    Integrable (fun w => ⨆ h ∈ localizedBall (shiftedClass (linearPredictorClass d) f_star) δ x,
      |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) (stdGaussianPi n) := by
  rw [shiftedClass_eq_self_of_linear hf_star]
  exact localGaussianComplexity_integrand_integrable n (linearPredictorClass d) δ hδ x
end LeastSquares
