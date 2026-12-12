-- Prove2me | solution 2 for Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:59:51.707758+00:00
-- url     : https://prove2.me/submissions/9e8fe768-fe63-47ee-9517-1bd8cfb9652c

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Prime.Basic
import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (f : Nat → Int) (n : Nat) :
    sum1ToInt (fun k => -(f k)) n = -(sum1ToInt f n) := by
  unfold sum1ToInt
  induction n with
  | zero => simp [sumRangeInt]
  | succ n ih => simp only [sumRangeInt, ih]; ring
