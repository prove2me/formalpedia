-- Prove2me | solution 2 for Airr_9GB8VE.ElementaryNumberTheoryCore.sumRangeInt_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:55:08.151398+00:00
-- url     : https://prove2.me/submissions/9a96ed60-af6d-49ab-897d-c128d7384251

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (f g : Nat → Int) (n : Nat) :
    sumRangeInt (fun k => f k + g k) n = sumRangeInt f n + sumRangeInt g n := by
  induction n with
  | zero => simp [sumRangeInt]
  | succ n ih =>
    simp only [sumRangeInt, ih]
    omega
