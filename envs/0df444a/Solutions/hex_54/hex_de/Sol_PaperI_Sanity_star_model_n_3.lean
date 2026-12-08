-- Prove2me | solution 3 for PaperI.Sanity.star_model_n
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:30:56.262313+00:00
-- url     : https://prove2.me/submissions/06a5d2d3-4481-4646-916b-856f41d847a1

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
theorem solution : (Split.ofEquiv star eStar).n = 4 := by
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
