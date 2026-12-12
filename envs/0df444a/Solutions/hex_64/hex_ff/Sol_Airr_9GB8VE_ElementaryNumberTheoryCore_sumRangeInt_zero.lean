-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.sumRangeInt_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:53:30.250286+00:00
-- url     : https://prove2.me/submissions/b14d64e5-8cb4-4c55-b422-bc5d9a138104

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (n : Nat) : sumRangeInt (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRangeInt, ih]
