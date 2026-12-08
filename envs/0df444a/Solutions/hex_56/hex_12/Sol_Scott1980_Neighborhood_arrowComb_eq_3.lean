-- Prove2me | solution 3 for Scott1980.Neighborhood.arrowComb_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:10.948101+00:00
-- url     : https://prove2.me/submissions/213f039d-7bd5-4e3a-bb11-9ebb97d17cd5

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
theorem solution (a b : ApproximableMap U U) :
    arrowComb a b = iArrow.comp ((lamComb a b).comp jArrow) := by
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
  | (try unfold arrowComb; try unfold iArrow.comp; try unfold lamComb; first | rfl | ring | abel | norm_num | simp_all | grind)
