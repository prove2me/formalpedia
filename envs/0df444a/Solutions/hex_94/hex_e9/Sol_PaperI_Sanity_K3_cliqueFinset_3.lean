-- Prove2me | solution 3 for PaperI.Sanity.K3_cliqueFinset
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:08.362848+00:00
-- url     : https://prove2.me/submissions/d5a66ed6-c465-4f21-b68b-12afb8100e39

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
theorem solution : (⊤ : SimpleGraph (Fin 3)).cliqueFinset 3 = {univ} := by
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
  | (try unfold SimpleGraph; try unfold cliqueFinset; try unfold univ; first | rfl | omega | ring | norm_num | simp_all | grind)
