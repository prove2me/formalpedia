-- Prove2me | solution 1 for PaperI.Sanity.K3_hind
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:06:53.709245+00:00
-- url     : https://prove2.me/submissions/d91dcfb3-683a-4f9e-92b6-41112f9efb15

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
theorem _root_.solution : ∀ a b : Fin 0,
    ¬ (⊤ : SimpleGraph (Fin 3)).Adj (eK3 (Sum.inr a)) (eK3 (Sum.inr b)) := by decide
end PaperI.Sanity
