-- Prove2me | solution 2 for PaperI.Sanity.empty_model_n
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:32.704876+00:00
-- url     : https://prove2.me/submissions/8f08ae96-2e24-4797-8092-2c474cb918ca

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
