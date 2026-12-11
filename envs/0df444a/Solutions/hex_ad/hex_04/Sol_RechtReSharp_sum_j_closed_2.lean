-- Prove2me | solution 2 for RechtReSharp.sum_j_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:42:16.74784+00:00
-- url     : https://prove2.me/submissions/9e04edf5-155d-4c38-bb37-80942a3a65f9

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution (k : Nat) :
    2 * powSum 1 k = (k : Int) * ((k : Int) - 1) := by
  induction k with
  | zero => simp [powSum]
  | succ m ih =>
    simp only [powSum, Int.pow_one]
    have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hcast]; grind
