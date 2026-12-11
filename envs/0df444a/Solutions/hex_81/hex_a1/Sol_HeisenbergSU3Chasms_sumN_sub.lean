-- Prove2me | solution 1 for HeisenbergSU3Chasms.sumN_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:59:19.045823+00:00
-- url     : https://prove2.me/submissions/69ef07eb-dc25-43c4-9fed-a5f72eb79416

import Mathlib
import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (n : Nat) (f g : Nat → Rat) :
    sumN n (fun i => f i - g i) = sumN n f - sumN n g := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp only [sumN, ih]; ring
