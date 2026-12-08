-- Prove2me | solution 3 for PaperI.Sanity.star_bridge_edgeCount
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:31:21.616197+00:00
-- url     : https://prove2.me/submissions/01017b5b-db44-4646-966b-9c16ed3c3739

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
theorem solution :
    (Split.ofEquiv star eStar).edgeCount = star.edgeFinset.card := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Split.ofEquiv; try unfold star; try unfold eStar; first | rfl | omega | ring | norm_num | simp_all | grind)
