-- Prove2me | solution 1 for addCircle_arc_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:41:12.54691+00:00
-- url     : https://prove2.me/submissions/40cbbd30-efe0-4c7f-936c-0ddc5ec07b2e

import Mathlib
import Definitions.hex_49.hex_3b.Def_OneMfld_CircleBlocks

set_option autoImplicit true
open Set
noncomputable section
theorem _root_.solution (c d : ℝ) :
    IsOpen (((↑) : ℝ → AddCircle (1:ℝ)) '' Ioo c d) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
