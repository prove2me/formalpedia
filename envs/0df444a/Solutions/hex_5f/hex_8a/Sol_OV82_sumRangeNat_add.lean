-- Prove2me | solution 1 for OV82.sumRangeNat_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:37:50.178033+00:00
-- url     : https://prove2.me/submissions/1f9b1cfa-a10f-4998-9518-1b5be0b6c3fb

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (f g : Nat → Nat) (m : Nat) :
    sumRangeNat (fun j => f j + g j) m = sumRangeNat f m + sumRangeNat g m := by
  induction m with
  | zero => simp [sumRangeNat]
  | succ m ih => simp only [sumRangeNat, ih]; omega
