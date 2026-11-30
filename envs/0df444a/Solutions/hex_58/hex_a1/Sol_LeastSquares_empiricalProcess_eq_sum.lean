-- Prove2me | solution 1 for LeastSquares.empiricalProcess_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:09:58.448624+00:00
-- url     : https://prove2.me/submissions/93e5a9e9-cec6-4461-aa04-c069ab64c309

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (x : Fin n → X) (g : X → ℝ) (w : Fin n → ℝ) :
    empiricalProcess n x g w = ∑ i, (n : ℝ)⁻¹ * g (x i) * w i := by
  unfold empiricalProcess
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring
end LeastSquares
