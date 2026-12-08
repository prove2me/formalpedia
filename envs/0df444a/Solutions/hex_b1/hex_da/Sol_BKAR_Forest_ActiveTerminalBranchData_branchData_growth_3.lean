-- Prove2me | solution 3 for BKAR.Forest.ActiveTerminalBranchData.branchData_growth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:49:04.206483+00:00
-- url     : https://prove2.me/submissions/5cd7d227-4967-4e25-b8a5-a3d7268a91c9

import Definitions.hex_2d.hex_7f.Def_BKAR_OrderedRemainder
import Definitions.hex_6b.hex_2c.Def_BKAR_OrderedTerminalGrowth
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveTerminalBranchData
variable {F : Forest V}
theorem solution (data : ActiveTerminalBranchData F)
    (e : {e // e ∈ F.activeEdges}) :
    data.branchData.growth e = (data.growth e).growth := by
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
  | (try unfold data.branchData.growth; try unfold data.growth; try unfold growth; first | rfl | ring | abel | norm_num | simp_all | grind)
