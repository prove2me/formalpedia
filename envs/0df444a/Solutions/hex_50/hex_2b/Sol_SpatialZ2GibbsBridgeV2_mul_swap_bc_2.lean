-- Prove2me | solution 2 for SpatialZ2GibbsBridgeV2.mul_swap_bc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:54:38.924249+00:00
-- url     : https://prove2.me/submissions/7f7ed31e-8c30-435f-9265-98b6956f1d6c

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem solution (a b c : Int) : a * b * c = a * c * b := by
  rw [Int.mul_assoc a b c, Int.mul_comm b c, ← Int.mul_assoc]
