-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:59:40.731065+00:00
-- url     : https://prove2.me/submissions/02581daf-61a8-426a-9a06-9056cad43587

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (f : Nat → Int) (n : Nat) :
    sum1ToInt (fun k => -(f k)) n = -(sum1ToInt f n) := by
  unfold sum1ToInt
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRangeInt, ih]
    omega
