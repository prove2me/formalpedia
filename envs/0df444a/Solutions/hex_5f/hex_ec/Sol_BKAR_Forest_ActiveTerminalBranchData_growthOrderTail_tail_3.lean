-- Prove2me | solution 3 for BKAR.Forest.ActiveTerminalBranchData.growthOrderTail_tail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:21:38.704753+00:00
-- url     : https://prove2.me/submissions/78eb3c41-adef-4ad0-871a-6b1c152f23b5

import Definitions.hex_5e.hex_83.Def_BKAR_CubePartition_Branches
import Definitions.hex_f2.hex_c0.Def_BKAR_CubePartition_Support_Growth
import Theorems.hex_9f.hex_7c.Thm_BKAR_OrderedSimplexParams_tail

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
    (data.growthOrderTail e).2 = (data.tail e).order := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold data.growthOrderTail; try unfold data.tail; try unfold order; first | rfl | ring | abel | norm_num | simp_all | grind)
