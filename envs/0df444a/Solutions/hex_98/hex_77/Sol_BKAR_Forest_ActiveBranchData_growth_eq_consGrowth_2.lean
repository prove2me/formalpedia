-- Prove2me | solution 2 for BKAR.Forest.ActiveBranchData.growth_eq_consGrowth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:54:15.714652+00:00
-- url     : https://prove2.me/submissions/2432ab03-e002-4c96-84d4-9068a733060b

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
    data.growth e = (data.extension e).consGrowth (data.tail e) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
