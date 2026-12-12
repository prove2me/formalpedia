-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.sumRangeInt_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:53:39.600647+00:00
-- url     : https://prove2.me/submissions/512d7c60-b1cc-47c6-b6e2-a27910c7d236

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (f g : Nat → Int) (n : Nat) :
    sumRangeInt (fun k => f k + g k) n = sumRangeInt f n + sumRangeInt g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRangeInt, ih]; omega
