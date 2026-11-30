-- Prove2me | solution 1 for PaperI.Sanity.K3_cliqueFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:07:19.751589+00:00
-- url     : https://prove2.me/submissions/656046a0-8926-4dcc-9718-e80cff59a358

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
theorem _root_.solution : (⊤ : SimpleGraph (Fin 3)).cliqueFinset 3 = {univ} := by decide
end PaperI.Sanity
