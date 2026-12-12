-- Prove2me | solution 1 for OV82.sumRangeNat_succ_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:41:51.701079+00:00
-- url     : https://prove2.me/submissions/9839abd7-206e-424c-8e56-7c2106e667ba

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (f : Nat → Nat) (m : Nat) :
    sumRangeNat f (m + 1) = f 0 + sumRangeNat (fun j => f (j + 1)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change sumRangeNat f (m + 1) + f (m + 2) = f 0 + (sumRangeNat (fun j => f (j + 1)) m + f (m + 2))
    rw [ih, Nat.add_assoc]
