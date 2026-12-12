-- Prove2me | solution 1 for OV82.sumRangeNat_mod2_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:43:37.58284+00:00
-- url     : https://prove2.me/submissions/14062edb-99ad-482d-8ace-54cdc4ebb264

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (f g : Nat → Nat) (m : Nat)
    (h : ∀ j, j ≤ m → f j % 2 = g j % 2) :
    sumRangeNat f m % 2 = sumRangeNat g m % 2 := by
  induction m with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    simp only [sumRangeNat]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h (m + 1) (Nat.le_refl _)
    omega
