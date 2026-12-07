-- Prove2me | solution 2 for BKAR.Forest.ActiveBranchData.growth_firstStep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:14:19.56356+00:00
-- url     : https://prove2.me/submissions/937b003b-64f4-4cdc-99bd-e430a8993b77

import Definitions.hex_72.hex_4d.Def_BKAR_OrderedRecursion
import Definitions.hex_2d.hex_7f.Def_BKAR_OrderedRemainder
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveBranchData
variable {F : Forest V}
theorem solution (data : ActiveBranchData F)
    (e : {e // e ∈ F.activeEdges}) :
    (data.growth e).firstStep = (data.extension e).extension := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
