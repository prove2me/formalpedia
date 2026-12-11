-- Prove2me | solution 1 for HeisenbergSU3Chasms.sumN_succ_front
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:02:20.60807+00:00
-- url     : https://prove2.me/submissions/9c168492-236d-4ee4-b3e3-bfaf42c5f7e4

import Mathlib
import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (k : Nat) (f : Nat → Rat) :
    sumN (k + 1) f = f 0 + sumN k (fun i => f (i + 1)) := by
  induction k with
  | zero => simp [sumN]
  | succ k ih => rw [sumN, ih]; simp only [sumN]; ring
