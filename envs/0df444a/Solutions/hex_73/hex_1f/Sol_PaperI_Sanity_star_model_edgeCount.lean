-- Prove2me | solution 1 for PaperI.Sanity.star_model_edgeCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:10:32.814798+00:00
-- url     : https://prove2.me/submissions/0a7487a2-67fd-42ae-90b5-819263d0dcdc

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
theorem _root_.solution : (Split.ofEquiv star eStar).edgeCount = 3 := by decide
end PaperI.Sanity
