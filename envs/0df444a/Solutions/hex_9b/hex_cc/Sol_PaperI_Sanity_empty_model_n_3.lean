-- Prove2me | solution 3 for PaperI.Sanity.empty_model_n
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:31.423689+00:00
-- url     : https://prove2.me/submissions/2c52ddac-af46-4031-ab78-674f07652ef2

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
theorem solution : (Split.ofEquiv (⊥ : SimpleGraph (Fin 2)) eEmpty).n = 2 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold SimpleGraph; try unfold eEmpty; first | rfl | simp_all | ring | omega | grind | aesop)
