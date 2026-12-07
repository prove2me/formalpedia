-- Prove2me | solution 2 for PaperI.Sanity.K3_model_edgeCount
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:26:36.326575+00:00
-- url     : https://prove2.me/submissions/ca5d8455-a60b-45c6-8dbe-f2b944f90d09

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
