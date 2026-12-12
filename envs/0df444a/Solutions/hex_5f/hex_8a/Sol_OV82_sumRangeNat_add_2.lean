-- Prove2me | solution 2 for OV82.sumRangeNat_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:41:29.174284+00:00
-- url     : https://prove2.me/submissions/25ead6ea-411e-406f-bf38-4b1bbade1296

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (f g : Nat → Nat) (m : Nat) :
    sumRangeNat (fun j => f j + g j) m = sumRangeNat f m + sumRangeNat g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumRangeNat, ih]
    omega
