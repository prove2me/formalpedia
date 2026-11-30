-- Prove2me | solution 1 for Kyprianou.Ch05.stableDensityDilationPointwiseV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:24:31.456072+00:00
-- url     : https://prove2.me/submissions/1faccff2-96ad-4c36-a953-d9ce51965dfe

import Theorems.hex_5c.hex_24.Thm_Kyprianou_Ch05_stablePassagePowerScalingV1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Stable joint density transforms under positive dilation. -/
theorem solution (alpha x u y : Real) (hx : 0 < x) (hu : 0 < u)
    (hy : 0 < y) (hy1 : y < 1) :
    ENNReal.ofReal (x^2) * ENNReal.ofReal
      ((alpha * Real.sin (Real.pi*alpha) / Real.pi) *
        (x-x*y) ^ (alpha-1) * (x*y+x*u) ^ (-1-alpha)) =
      ENNReal.ofReal ((alpha * Real.sin (Real.pi*alpha) / Real.pi) *
        (1-y) ^ (alpha-1) * (y+u) ^ (-1-alpha)) := by
  rw [← ENNReal.ofReal_mul (sq_nonneg x)]
  congr 1
  have h := Kyprianou.Ch05.stablePassagePowerScalingV1 alpha x u y hx hu hy hy1
  calc
    _ = (alpha * Real.sin (Real.pi*alpha) / Real.pi) *
      (x^2 * ((x-x*y) ^ (alpha-1) * (x*y+x*u) ^ (-1-alpha))) := by ring
    _ = _ := by rw [h]; ring
