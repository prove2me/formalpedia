-- Prove2me | solution 2 for BKAR.Forest.TerminalGrowth.support_edges
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:22.347645+00:00
-- url     : https://prove2.me/submissions/73d81703-203a-4d1f-8142-d59ae676bfcb

import Definitions.hex_2d.hex_7f.Def_BKAR_OrderedRemainder
import Definitions.hex_6b.hex_2c.Def_BKAR_OrderedTerminalGrowth
import Theorems.hex_17.hex_1c.Thm_BKAR_Forest_OrderedGrowth_support_edges
import Theorems.hex_85.hex_af.Thm_BKAR_Forest_support_edges

set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.TerminalGrowth
variable {F : Forest V}
theorem solution (data : TerminalGrowth F) :
    data.support.edges = data.terminal.edges := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
