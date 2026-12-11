-- Prove2me | solution 2 for HeisenbergSU3Chasms.sumN_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:02:09.460326+00:00
-- url     : https://prove2.me/submissions/bdb43e1a-311d-445f-aeb5-57ae36eeeb69

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (n : Nat) (f g : Nat → Rat) :
    sumN n (fun i => f i - g i) = sumN n f - sumN n g := by
  induction n with
  | zero => simp only [sumN]; grind
  | succ k ih => simp only [sumN, ih]; grind
