-- Prove2me | solution 1 for HeisenbergSU3Chasms.sumN_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:59:18.253795+00:00
-- url     : https://prove2.me/submissions/e3c11efb-47ff-48bc-8bd7-f7020cfd651c

import Mathlib
import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp only [sumN, ih]; ring
