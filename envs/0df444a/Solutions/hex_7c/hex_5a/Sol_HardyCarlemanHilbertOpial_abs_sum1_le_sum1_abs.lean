-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.abs_sum1_le_sum1_abs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:00:01.064294+00:00
-- url     : https://prove2.me/submissions/e49e7d0b-60b0-4459-82ba-6b1aeecbcdb8

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial
theorem solution (d : Nat → Int) :
    ∀ k : Nat, ((sum1 d k).natAbs : Int) ≤ sum1 (fun j => ((d j).natAbs : Int)) k := by
  intro k
  induction k with
  | zero => simp [sum1]
  | succ k ih =>
    simp only [sum1]
    have := Int.natAbs_add_le (sum1 d k) (d (k+1))
    omega
