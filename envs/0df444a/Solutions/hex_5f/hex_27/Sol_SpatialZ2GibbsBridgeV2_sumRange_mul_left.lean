-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.sumRange_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:52:47.594651+00:00
-- url     : https://prove2.me/submissions/b4de74d3-69cc-4d57-b1b4-2fccf6a7a503

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem solution (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange]
    rw [ih, Int.mul_add]
