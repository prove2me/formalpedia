-- Prove2me | solution 2 for BKAR.Forest.ActiveBranchData.growth_tailGrowth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:04:21.131903+00:00
-- url     : https://prove2.me/submissions/e6d0e793-716f-4fa3-845c-652c263ba4be

import Definitions.hex_72.hex_4d.Def_BKAR_OrderedRecursion
import Definitions.hex_2d.hex_7f.Def_BKAR_OrderedRemainder
import Theorems.hex_9f.hex_7c.Thm_BKAR_OrderedSimplexParams_tail

set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveBranchData
variable {F : Forest V}
theorem solution (data : ActiveBranchData F)
    (e : {e // e ∈ F.activeEdges}) :
    (data.growth e).tailGrowth = data.tail e := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
