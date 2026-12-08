-- Prove2me | solution 3 for PaperI.Sanity.K3_model_edgeCount
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:31:21.192616+00:00
-- url     : https://prove2.me/submissions/17bc7d67-b58a-4f13-95a6-bcdddabe14aa

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
theorem solution : (Split.ofEquiv (⊤ : SimpleGraph (Fin 3)) eK3).edgeCount = 3 := by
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
  | (try unfold SimpleGraph; try unfold eK3; try unfold edgeCount; first | rfl | omega | ring | norm_num | simp_all | grind)
