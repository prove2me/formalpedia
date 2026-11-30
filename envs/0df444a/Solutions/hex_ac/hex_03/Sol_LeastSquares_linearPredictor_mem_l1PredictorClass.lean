-- Prove2me | solution 1 for LeastSquares.linearPredictor_mem_l1PredictorClass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:21:11.808157+00:00
-- url     : https://prove2.me/submissions/b6424be4-ad48-43cf-b5d9-1288f5b8cc01

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {θ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hθ : l1norm θ ≤ R) :
    (fun x => @inner ℝ _ _ θ x) ∈ l1PredictorClass d R :=
  ⟨θ, hθ, rfl⟩
end LeastSquares
