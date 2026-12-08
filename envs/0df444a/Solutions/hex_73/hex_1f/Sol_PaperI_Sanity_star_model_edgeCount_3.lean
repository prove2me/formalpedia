-- Prove2me | solution 3 for PaperI.Sanity.star_model_edgeCount
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:45:18.189862+00:00
-- url     : https://prove2.me/submissions/798ba8ef-13d5-4f5b-b6c7-9c8716fdd786

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
theorem solution : (Split.ofEquiv star eStar).edgeCount = 3 := by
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
  | (try unfold Split.ofEquiv; try unfold star; try unfold eStar; first | rfl | ring | abel | norm_num | simp_all | grind)
