-- Prove2me | solution 2 for BKAR.Forest.ActiveTerminalBranchData.growthOrderTail_first
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:30:03.136311+00:00
-- url     : https://prove2.me/submissions/966b8500-dcd3-470f-a609-142e5ef56c34

import Definitions.hex_5e.hex_83.Def_BKAR_CubePartition_Branches
import Definitions.hex_f2.hex_c0.Def_BKAR_CubePartition_Support_Growth
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveTerminalBranchData
variable {F : Forest V}
theorem solution
    (data : ActiveTerminalBranchData (Forest.empty V))
    (e : {e // e ∈ (Forest.empty V).activeEdges}) :
    (data.growthOrderTail e).1.val = e.val := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
