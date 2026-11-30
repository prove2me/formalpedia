-- Prove2me | solution 1 for PaperI.Sanity.star_model_n
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:10:33.283546+00:00
-- url     : https://prove2.me/submissions/111ec68b-9af1-41f3-a856-286a32503eb8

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
theorem _root_.solution : (Split.ofEquiv star eStar).n = 4 := by decide
end PaperI.Sanity
