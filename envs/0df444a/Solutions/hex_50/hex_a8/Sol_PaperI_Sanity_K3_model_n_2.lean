-- Prove2me | solution 2 for PaperI.Sanity.K3_model_n
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:47.775784+00:00
-- url     : https://prove2.me/submissions/38f0c277-01d1-4451-ab70-a740781e735e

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
