-- Prove2me | solution 2 for OV82.sumRangeNat_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:41:17.811918+00:00
-- url     : https://prove2.me/submissions/31a24877-383a-4895-bf82-a62c6a7ba1fe

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (f g : Nat → Nat) (m : Nat)
    (h : ∀ j, j ≤ m → f j = g j) : sumRangeNat f m = sumRangeNat g m := by
  induction m with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    simp only [sumRangeNat]
    rw [ih (fun j hj => h j (by omega)), h (m + 1) (Nat.le_refl _)]
