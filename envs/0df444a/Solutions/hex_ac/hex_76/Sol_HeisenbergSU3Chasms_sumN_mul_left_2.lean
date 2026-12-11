-- Prove2me | solution 2 for HeisenbergSU3Chasms.sumN_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:02:20.817418+00:00
-- url     : https://prove2.me/submissions/cbf7ffba-c15a-4084-8277-29370035edce

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => simp only [sumN]; grind
  | succ k ih => simp only [sumN, ih]; grind
