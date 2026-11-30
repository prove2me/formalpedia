-- Prove2me | solution 1 for PaperI.Sanity.empty_hind
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:07:19.054956+00:00
-- url     : https://prove2.me/submissions/549441bb-0c17-4795-997e-49f3bdaa4779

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
theorem _root_.solution : ∀ a b : Fin 2,
    ¬ (⊥ : SimpleGraph (Fin 2)).Adj (eEmpty (Sum.inr a)) (eEmpty (Sum.inr b)) := by decide
end PaperI.Sanity
