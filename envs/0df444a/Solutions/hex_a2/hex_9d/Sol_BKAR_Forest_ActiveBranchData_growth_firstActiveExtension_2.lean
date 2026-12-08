-- Prove2me | solution 2 for BKAR.Forest.ActiveBranchData.growth_firstActiveExtension
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:56:31.186097+00:00
-- url     : https://prove2.me/submissions/ebf29338-42af-4b0a-8186-0da6e0dfca8b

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
    (data.growth e).firstActiveExtension = data.extension e := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
