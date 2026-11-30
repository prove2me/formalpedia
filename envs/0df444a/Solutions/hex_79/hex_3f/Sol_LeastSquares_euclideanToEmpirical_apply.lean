-- Prove2me | solution 1 for LeastSquares.euclideanToEmpirical_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:23:48.545234+00:00
-- url     : https://prove2.me/submissions/f8e173b1-cdf1-44b2-b81a-a85f8db250ab

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    euclideanToEmpirical n v i = v i := rfl
end LeastSquares
