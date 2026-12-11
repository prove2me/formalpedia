-- Prove2me | solution 1 for RechtReSharp.sum_j_closed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:40:05.512898+00:00
-- url     : https://prove2.me/submissions/ad80defa-d72d-4684-a2fa-c3979a1ad5b4

import Mathlib
import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution (k : Nat) :
    2 * powSum 1 k = (k : Int) * ((k : Int) - 1) := by
  induction k with
  | zero => simp [powSum]
  | succ n ih => simp only [powSum]; push_cast; nlinarith [ih]
