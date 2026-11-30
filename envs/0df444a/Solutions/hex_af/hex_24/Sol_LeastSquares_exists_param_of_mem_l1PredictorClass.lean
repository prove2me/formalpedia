-- Prove2me | solution 1 for LeastSquares.exists_param_of_mem_l1PredictorClass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:21:16.751818+00:00
-- url     : https://prove2.me/submissions/fe787c30-c968-4329-8493-01354d989c1b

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
theorem _root_.solution {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ}
    (hf : f ∈ l1PredictorClass d R) :
    ∃ θ : EuclideanSpace ℝ (Fin d), l1norm θ ≤ R ∧ ∀ x, f x = @inner ℝ _ _ θ x := by
  obtain ⟨θ, hθ_norm, hθ_eq⟩ := hf
  exact ⟨θ, hθ_norm, fun x => congrFun hθ_eq x⟩
end LeastSquares
