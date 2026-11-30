-- Prove2me | solution 1 for reflect_image_Ioo_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:40:38.066942+00:00
-- url     : https://prove2.me/submissions/6873590c-941c-4ec0-be04-9257d0b1a42f

import Mathlib
import Definitions.hex_6a.hex_48.Def_OneMfld_UnitInterval
import Definitions.hex_38.hex_2c.Def_OneMfld_GlueBlocks

set_option autoImplicit true
open Set Topology
noncomputable section
theorem _root_.solution {q : NNReal} (_hq0 : 0 < q) (hq1 : q ≤ 1) :
    (fun y : NNReal => 1 - y) '' Ioo 0 q = Ioo (1 - q) 1 := by
  ext z
  constructor
  · rintro ⟨y, ⟨hy0, hyq⟩, rfl⟩
    exact ⟨tsub_lt_tsub_left_of_le hq1 hyq, tsub_lt_self one_pos hy0⟩
  · rintro ⟨hzq, hz1⟩
    refine ⟨1 - z, ⟨tsub_pos_of_lt hz1, ?_⟩, tsub_tsub_cancel_of_le hz1.le⟩
    rw [tsub_lt_iff_right hz1.le]
    exact (tsub_lt_iff_left hq1).mp hzq
