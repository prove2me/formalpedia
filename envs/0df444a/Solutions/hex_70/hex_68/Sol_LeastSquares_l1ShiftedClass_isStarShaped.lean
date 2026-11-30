-- Prove2me | solution 1 for LeastSquares.l1ShiftedClass_isStarShaped
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:21:43.800162+00:00
-- url     : https://prove2.me/submissions/e135c00a-8cea-4ccb-9bd7-124ee7ff1128

import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Theorems.hex_95.hex_2d.Thm_LeastSquares_zero_mem_l1ShiftedClass
import Theorems.hex_01.hex_ea.Thm_LeastSquares_smul_mem_l1ShiftedClass

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {R : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : l1norm θ_star ≤ R) :
    IsStarShaped (l1ShiftedClass d R θ_star) := by
  constructor
  · exact zero_mem_l1ShiftedClass hθ_star
  · intro h hh α hα_pos hα_le
    exact smul_mem_l1ShiftedClass hθ_star hh hα_pos hα_le
end LeastSquares
