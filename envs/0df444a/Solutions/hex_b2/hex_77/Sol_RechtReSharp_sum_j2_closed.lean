-- Prove2me | solution 1 for RechtReSharp.sum_j2_closed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:41:19.751201+00:00
-- url     : https://prove2.me/submissions/9d8c3318-99e8-4b1b-bebb-16d54f7d4f24

import Mathlib
import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution (k : Nat) :
    6 * powSum 2 k = ((k : Int) - 1) * (k : Int) * (2 * (k : Int) - 1) := by
  induction k with
  | zero => simp [powSum]
  | succ n ih => simp only [powSum]; push_cast; nlinarith [ih]
