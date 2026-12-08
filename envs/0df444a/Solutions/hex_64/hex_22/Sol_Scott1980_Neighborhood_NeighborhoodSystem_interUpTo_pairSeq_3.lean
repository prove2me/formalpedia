-- Prove2me | solution 3 for Scott1980.Neighborhood.NeighborhoodSystem.interUpTo_pairSeq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:10.074126+00:00
-- url     : https://prove2.me/submissions/2116c060-4138-4f60-8ef8-c4a72edd8f27

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Mathlib.Tactic
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
theorem solution (U W : Set α) :
    V.interUpTo (pairSeq U W) 2 = V.master ∩ U ∩ W := by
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
  | (try unfold V.interUpTo; try unfold pairSeq; try unfold V.master; first | rfl | ring | abel | norm_num | simp_all | grind)
