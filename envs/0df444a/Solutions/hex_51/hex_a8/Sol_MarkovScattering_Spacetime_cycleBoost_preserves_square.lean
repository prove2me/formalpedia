-- Prove2me | solution 1 for MarkovScattering.Spacetime.cycleBoost_preserves_square
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:05:34.316337+00:00
-- url     : https://prove2.me/submissions/6017964a-2aab-4a55-a52c-4d8f95e59c73

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open scoped BigOperators
open MarkovScattering.Spacetime



theorem solution (s : ℝ) (z : ℝ × ℝ) :
    cycleMinkowskiSquare (cycleBoost s z) = cycleMinkowskiSquare z := by
  change (z.1 * Real.cosh s + z.2 * Real.sinh s) ^ 2 -
    (z.2 * Real.cosh s + z.1 * Real.sinh s) ^ 2 = z.1 ^ 2 - z.2 ^ 2
  calc
    _ = (z.1 ^ 2 - z.2 ^ 2) * (Real.cosh s ^ 2 - Real.sinh s ^ 2) := by ring
    _ = _ := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]
