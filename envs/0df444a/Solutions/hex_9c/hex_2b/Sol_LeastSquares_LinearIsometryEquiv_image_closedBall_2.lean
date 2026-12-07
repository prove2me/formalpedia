-- Prove2me | solution 2 for LeastSquares.LinearIsometryEquiv.image_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:40:43.03393+00:00
-- url     : https://prove2.me/submissions/32086ff8-b20d-4dc5-b559-8aa33038a66c

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
theorem solution {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (r : ℝ) :
    e '' (Metric.closedBall 0 r) = Metric.closedBall 0 r := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
