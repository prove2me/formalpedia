-- Prove2me | solution 1 for LeastSquares.euclideanLocalizedBall_subset_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:24:31.431013+00:00
-- url     : https://prove2.me/submissions/58b96302-50a6-4591-8b2a-657d268599ea

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    euclideanLocalizedBall n d δ x ⊆
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ * Real.sqrt n) := by
  intro v hv
  unfold euclideanLocalizedBall euclideanBallOrigin at hv
  exact hv.1
end LeastSquares
