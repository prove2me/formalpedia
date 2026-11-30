-- Prove2me | solution 1 for LeastSquares.designMatrixRank_eq_d_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:24:15.129212+00:00
-- url     : https://prove2.me/submissions/764d747b-2402-49cf-bdb5-42ffc402b870

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Theorems.hex_b9.hex_7b.Thm_LeastSquares_designMatrixRange_finrank_eq_of_injective

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective (designMatrixMul x)) :
    designMatrixRank x = d := by
  unfold designMatrixRank
  exact designMatrixRange_finrank_eq_of_injective x hinj
end LeastSquares
