-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.sumRange_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:52:02.622335+00:00
-- url     : https://prove2.me/submissions/532fa88a-5695-4a68-8a1c-84fb0bed6451

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem solution (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange, ih]
