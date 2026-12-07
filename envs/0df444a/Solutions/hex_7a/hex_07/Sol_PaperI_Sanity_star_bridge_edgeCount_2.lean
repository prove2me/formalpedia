-- Prove2me | solution 2 for PaperI.Sanity.star_bridge_edgeCount
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:42.279489+00:00
-- url     : https://prove2.me/submissions/6f9e311d-e12a-4737-978c-d0f5f4d0db96

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
theorem solution :
    (Split.ofEquiv star eStar).edgeCount = star.edgeFinset.card := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
