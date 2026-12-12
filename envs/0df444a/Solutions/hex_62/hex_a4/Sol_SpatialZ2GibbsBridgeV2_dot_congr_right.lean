-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.dot_congr_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:55:23.78118+00:00
-- url     : https://prove2.me/submissions/86799540-a580-4de7-9295-9f6dd5ea823b

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964
import Theorems.hex_62.hex_88.Thm_SpatialZ2GibbsBridgeV2_sumRange_congr

open SpatialZ2GibbsBridgeV2

theorem solution {d : Nat} {u v v' : Nat → Int}
    (h : ∀ i, i < d → v i = v' i) : dot d u v = dot d u v' := by
  apply sumRange_congr
  intro i hi
  rw [h i hi]
