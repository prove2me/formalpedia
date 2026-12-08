-- Prove2me | solution 3 for BKAR.Forest.ActiveBranchData.growth_tailGrowth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:23:00.430087+00:00
-- url     : https://prove2.me/submissions/2410bcde-0ed2-4e4c-8584-d1e9ab326efe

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
  | (try unfold data.growth; try unfold tailGrowth; try unfold data.tail; first | rfl | ring | abel | norm_num | simp_all | grind)
