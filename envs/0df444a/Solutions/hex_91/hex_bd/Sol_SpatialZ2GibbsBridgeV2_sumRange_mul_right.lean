-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.sumRange_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:52:58.779974+00:00
-- url     : https://prove2.me/submissions/315f65c9-7637-4c4f-9ca9-358382b94995

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem solution (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange]
    rw [ih, Int.add_mul]
