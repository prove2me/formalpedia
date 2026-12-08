-- Prove2me | solution 3 for PaperI.Sanity.K3_model_n
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:22:53.240912+00:00
-- url     : https://prove2.me/submissions/bda7faaa-5910-4837-af0f-b8ca6f4d3021

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
theorem solution : (Split.ofEquiv (⊤ : SimpleGraph (Fin 3)) eK3).n = 3 := by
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
  | (try unfold SimpleGraph; try unfold eK3; first | rfl | omega | ring | norm_num | simp_all | grind)
