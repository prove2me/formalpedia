-- Prove2me | solution 2 for PaperI.Sanity.K3_cliqueFinset
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:03.073542+00:00
-- url     : https://prove2.me/submissions/fdaa1c5b-3ad5-49d7-85c0-b882f87b9c11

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
