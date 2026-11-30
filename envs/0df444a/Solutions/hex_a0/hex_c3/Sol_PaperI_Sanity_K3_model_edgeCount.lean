-- Prove2me | solution 1 for PaperI.Sanity.K3_model_edgeCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:09:23.804249+00:00
-- url     : https://prove2.me/submissions/8f26af21-be21-411e-83af-e130f2fb8ae8

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity

set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
namespace PaperI.Sanity
theorem _root_.solution : (Split.ofEquiv (⊤ : SimpleGraph (Fin 3)) eK3).edgeCount = 3 := by
  decide
end PaperI.Sanity
