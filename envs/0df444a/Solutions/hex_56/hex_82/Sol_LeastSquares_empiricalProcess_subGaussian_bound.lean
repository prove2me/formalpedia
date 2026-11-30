-- Prove2me | solution 1 for LeastSquares.empiricalProcess_subGaussian_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:19:22.296913+00:00
-- url     : https://prove2.me/submissions/cb59fbd8-e027-425d-8e65-01a7a925b3b5

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Theorems.hex_0a.hex_70.Thm_LeastSquares_empiricalProcess_increment_mgf

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (hn : 0 < n) (x : Fin n → X)
    (g₁ g₂ : X → ℝ) (t : ℝ) :
    ∫ w, Real.exp (t * (empiricalProcess n x g₁ w - empiricalProcess n x g₂ w))
      ∂(stdGaussianPi n) ≤
    Real.exp (t^2 * (1 / n) * (empiricalNorm n (diffValues n x g₁ g₂))^2 / 2) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  rw [empiricalProcess_increment_mgf n x g₁ g₂ t]
  apply le_of_eq
  congr 1
  ring
end LeastSquares
