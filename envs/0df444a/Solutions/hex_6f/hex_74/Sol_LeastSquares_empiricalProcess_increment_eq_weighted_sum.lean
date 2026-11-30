-- Prove2me | solution 1 for LeastSquares.empiricalProcess_increment_eq_weighted_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:13:39.157346+00:00
-- url     : https://prove2.me/submissions/24df0746-5310-48e0-ab2e-d79f47194d7d

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Theorems.hex_58.hex_a1.Thm_LeastSquares_empiricalProcess_eq_sum
import Theorems.hex_ba.hex_5d.Thm_LeastSquares_empiricalProcess_sub

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (x : Fin n → X)
    (g₁ g₂ : X → ℝ) (w : Fin n → ℝ) :
    empiricalProcess n x g₁ w - empiricalProcess n x g₂ w =
    ∑ i, (n : ℝ)⁻¹ * (diffValues n x g₁ g₂ i) * w i := by
  rw [empiricalProcess_sub, empiricalProcess_eq_sum]
  unfold diffValues
  rfl
end LeastSquares
