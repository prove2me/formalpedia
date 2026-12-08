-- Prove2me | solution 3 for BKAR.Forest.ActiveBranchData.growth_firstStep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:48:45.808366+00:00
-- url     : https://prove2.me/submissions/9a77d536-56a6-4f86-9fce-43efd9feaf62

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
  | (try unfold data.growth; try unfold firstStep; try unfold data.extension; first | rfl | ring | abel | norm_num | simp_all | grind)
