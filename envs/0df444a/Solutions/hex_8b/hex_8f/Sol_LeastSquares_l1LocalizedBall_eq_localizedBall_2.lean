-- Prove2me | solution 2 for LeastSquares.l1LocalizedBall_eq_localizedBall
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:31:19.558057+00:00
-- url     : https://prove2.me/submissions/11c02cc4-9c34-4458-92d8-f68f50fa9a66

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
theorem solution (d : ℕ) (R δ : ℝ) (θ_star : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    l1LocalizedBall d R δ θ_star x = localizedBall (l1ShiftedClass d R θ_star) δ x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
