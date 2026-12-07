-- Prove2me | solution 2 for PaperI.Sanity.star_model_edgeCount
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:14:22.367792+00:00
-- url     : https://prove2.me/submissions/89eea1b0-7777-4fee-986f-8c31965f378a

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
theorem solution : (Split.ofEquiv star eStar).edgeCount = 3 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
