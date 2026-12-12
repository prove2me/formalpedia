-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.sumRange_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:53:45.860964+00:00
-- url     : https://prove2.me/submissions/5ea0d87a-706b-4508-aec4-25f2b1632386

import Mathlib
import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem solution (n : Nat) (c : Int) : sumRange n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih]; push_cast; ring
