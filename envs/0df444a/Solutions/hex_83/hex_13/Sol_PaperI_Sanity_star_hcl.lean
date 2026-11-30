-- Prove2me | solution 1 for PaperI.Sanity.star_hcl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:06:54.261795+00:00
-- url     : https://prove2.me/submissions/4ae0a401-7a73-4ce1-9f6f-1f76dbecc68b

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
theorem _root_.solution : ∀ i j : Fin 1, i ≠ j → star.Adj (eStar (Sum.inl i)) (eStar (Sum.inl j)) := by
  decide
end PaperI.Sanity
