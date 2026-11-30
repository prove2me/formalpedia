-- Prove2me | solution 1 for addCircle_arc_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:41:07.843456+00:00
-- url     : https://prove2.me/submissions/70f6f7c5-c16d-4ef2-8b87-b9996b773841

import Mathlib
import Definitions.hex_49.hex_3b.Def_OneMfld_CircleBlocks

set_option autoImplicit true
open Set
noncomputable section
theorem _root_.solution (c d : ℝ) :
    IsClosed (((↑) : ℝ → AddCircle (1:ℝ)) '' Icc c d) := by
  have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  exact (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
