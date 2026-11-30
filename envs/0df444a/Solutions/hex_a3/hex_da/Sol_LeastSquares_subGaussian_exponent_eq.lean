-- Prove2me | solution 1 for LeastSquares.subGaussian_exponent_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:19:09.508831+00:00
-- url     : https://prove2.me/submissions/6ebb97df-bf90-4482-bb63-9b7214c6da78

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (hn : 0 < n) (d : ℝ) :
    d^2 / (2 * n) = (subGaussianParam n)^2 * d^2 / 2 := by
  unfold subGaussianParam
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (1 / Real.sqrt n)^2 = 1 / n := by
    rw [div_pow, one_pow, sq_sqrt (le_of_lt hn_pos)]
  rw [h1]
  ring
end LeastSquares
