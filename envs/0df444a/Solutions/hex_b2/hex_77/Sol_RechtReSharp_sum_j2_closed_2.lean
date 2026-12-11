-- Prove2me | solution 2 for RechtReSharp.sum_j2_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:42:33.742938+00:00
-- url     : https://prove2.me/submissions/ee874be1-d0c5-4378-a7dd-92c1f8119a90

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution (k : Nat) :
    6 * powSum 2 k = ((k : Int) - 1) * (k : Int) * (2 * (k : Int) - 1) := by
  induction k with
  | zero => simp [powSum]
  | succ m ih =>
    simp only [powSum]
    have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    have hp : ((m : Int) ^ 2) = (m : Int) * (m : Int) := by grind
    rw [hcast, hp]; grind
