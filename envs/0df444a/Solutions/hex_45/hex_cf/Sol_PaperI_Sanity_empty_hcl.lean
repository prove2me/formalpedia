-- Prove2me | solution 1 for PaperI.Sanity.empty_hcl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:07:08.339871+00:00
-- url     : https://prove2.me/submissions/0883d96a-56cd-48f4-8622-81b13f3774d3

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
theorem _root_.solution : ∀ i j : Fin 0, i ≠ j →
    (⊥ : SimpleGraph (Fin 2)).Adj (eEmpty (Sum.inl i)) (eEmpty (Sum.inl j)) := by decide
end PaperI.Sanity
