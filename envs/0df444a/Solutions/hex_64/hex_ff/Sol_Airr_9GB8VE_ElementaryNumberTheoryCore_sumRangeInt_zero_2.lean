-- Prove2me | solution 2 for Airr_9GB8VE.ElementaryNumberTheoryCore.sumRangeInt_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:55:30.985517+00:00
-- url     : https://prove2.me/submissions/58fa0984-cf2e-4f5f-8c3f-ddfae42a473f

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (n : Nat) : sumRangeInt (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRangeInt, ih, Int.add_zero]
