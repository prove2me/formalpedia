-- Prove2me | solution 1 for OV82.sumRangeNat_congr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:38:16.339331+00:00
-- url     : https://prove2.me/submissions/7345bd51-e5a6-45dd-9e17-4f93afccb554

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (f g : Nat → Nat) (m : Nat)
    (h : ∀ j, j ≤ m → f j = g j) : sumRangeNat f m = sumRangeNat g m := by
  induction m with
  | zero => simp [sumRangeNat, h 0 (Nat.le_refl _)]
  | succ m ih =>
    simp only [sumRangeNat]
    rw [ih (fun j hj => h j (by omega)), h (m+1) (Nat.le_refl _)]
