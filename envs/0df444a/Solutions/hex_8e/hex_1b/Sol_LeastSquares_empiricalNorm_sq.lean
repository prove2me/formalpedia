-- Prove2me | solution 1 for LeastSquares.empiricalNorm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:34:54.748146+00:00
-- url     : https://prove2.me/submissions/158ae7d7-6bcf-4dd6-b9b8-a8d259722f29

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (f : Fin n → ℝ) :
    (empiricalNorm n f) ^ 2 = (n : ℝ)⁻¹ * ∑ k : Fin n, f k ^ 2 := by
  unfold empiricalNorm
  rw [sq_sqrt]
  apply mul_nonneg
  · exact inv_nonneg.mpr (Nat.cast_nonneg n)
  · exact sum_nonneg fun i _ => sq_nonneg _
end LeastSquares
