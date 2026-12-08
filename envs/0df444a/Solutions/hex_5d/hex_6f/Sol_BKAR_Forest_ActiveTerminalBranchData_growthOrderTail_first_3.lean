-- Prove2me | solution 3 for BKAR.Forest.ActiveTerminalBranchData.growthOrderTail_first
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:21:07.345088+00:00
-- url     : https://prove2.me/submissions/847d4e0d-866c-4b7c-aeac-cb90c37c2817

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
  | (try unfold data.growthOrderTail; try unfold val; try unfold e.val; first | rfl | ring | abel | norm_num | simp_all | grind)
