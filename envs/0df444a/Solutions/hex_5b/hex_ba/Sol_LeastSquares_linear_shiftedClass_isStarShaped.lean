-- Prove2me | solution 1 for LeastSquares.linear_shiftedClass_isStarShaped
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:20:48.366691+00:00
-- url     : https://prove2.me/submissions/b13d3d7e-18ed-4eb4-a88e-957a5105acf4

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
import Theorems.hex_c5.hex_e7.Thm_LeastSquares_linearPredictorClass_isStarShaped
import Theorems.hex_76.hex_02.Thm_LeastSquares_shiftedClass_eq_self_of_linear


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_star : f_star ∈ linearPredictorClass d) :
    IsStarShaped (shiftedClass (linearPredictorClass d) f_star) := by
  rw [shiftedClass_eq_self_of_linear hf_star]
  exact linearPredictorClass_isStarShaped
end LeastSquares
