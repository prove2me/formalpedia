-- Prove2me | solution 1 for BuenoPerez2026.mul_sub_lt_mul_sub
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T03:04:08.504616+00:00
-- url     : https://prove2.me/submissions/e1374410-fef1-4370-869a-f2e51d1bc773

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib
open BuenoPerez2026

open Matrix

theorem solution (N s t : ℝ) (hst : s < t) (ht : t ≤ N / 2) :
    s * (N - s) < t * (N - t) := by
  nlinarith [mul_pos (sub_pos.2 hst) (show 0 < N - t - s by linarith)]


