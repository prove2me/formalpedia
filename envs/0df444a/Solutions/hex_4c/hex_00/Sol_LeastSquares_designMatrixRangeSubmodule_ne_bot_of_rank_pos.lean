-- Prove2me | solution 1 for LeastSquares.designMatrixRangeSubmodule_ne_bot_of_rank_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:24:17.082796+00:00
-- url     : https://prove2.me/submissions/afab8bb1-2843-4bf5-bcb5-7fe34cb0b64c

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Theorems.hex_f7.hex_65.Thm_LeastSquares_designMatrixRank_pos_iff

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hr : 0 < designMatrixRank x) :
    designMatrixRangeSubmodule x ≠ ⊥ := by
  rw [designMatrixRank_pos_iff] at hr
  obtain ⟨θ, hθ⟩ := hr
  intro h
  apply hθ
  have hmem : designMatrixMul x θ ∈ designMatrixRangeSubmodule x := by
    unfold designMatrixRangeSubmodule
    exact LinearMap.mem_range_self _ θ
  rw [h] at hmem
  exact (Submodule.mem_bot ℝ).mp hmem
end LeastSquares
