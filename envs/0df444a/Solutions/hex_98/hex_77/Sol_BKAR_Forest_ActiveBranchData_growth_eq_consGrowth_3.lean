-- Prove2me | solution 3 for BKAR.Forest.ActiveBranchData.growth_eq_consGrowth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:49:25.71143+00:00
-- url     : https://prove2.me/submissions/acf1caf6-36fb-4f9d-99d6-a515831cb0ee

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
  | (try unfold data.growth; try unfold data.extension; try unfold consGrowth; first | rfl | ring | abel | norm_num | simp_all | grind)
