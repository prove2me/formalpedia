-- Prove2me | solution 3 for PaperI.Sanity.star_cliqueFinset
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:30:23.204851+00:00
-- url     : https://prove2.me/submissions/e57b9b35-bceb-4fd2-a7d7-7b6110d08713

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
theorem solution : star.cliqueFinset 3 = ∅ := by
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
  | (try unfold star.cliqueFinset; first | rfl | ring | abel | norm_num | simp_all | grind)
