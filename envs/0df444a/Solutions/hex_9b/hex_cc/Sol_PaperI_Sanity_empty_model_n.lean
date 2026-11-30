-- Prove2me | solution 1 for PaperI.Sanity.empty_model_n
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:11:35.855346+00:00
-- url     : https://prove2.me/submissions/64f4fd37-e105-4092-92f1-dfd000423ff0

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
theorem _root_.solution : (Split.ofEquiv (⊥ : SimpleGraph (Fin 2)) eEmpty).n = 2 := by decide
end PaperI.Sanity
