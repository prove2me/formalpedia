-- Prove2me | solution 1 for ElliottHalberstam.natLog_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:09:41.781147+00:00
-- url     : https://prove2.me/submissions/bc571e7e-943a-46ee-bcfa-2c3829761d94

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution {X : ℕ} {x : ℝ} (hx1 : 1 ≤ x) (hx : (X : ℝ) ≤ x) :
    (Nat.log 2 X : ℝ) ≤ 2 * Real.log x := by
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simpa using hlogx
  have h1 : ((2 : ℝ)) ^ Nat.log 2 X ≤ x := by
    have : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 hX.ne'
    exact (by exact_mod_cast this : ((2 : ℝ)) ^ Nat.log 2 X ≤ X).trans hx
  have h2 : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log x := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h1
  have := Real.log_two_gt_d9
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]
