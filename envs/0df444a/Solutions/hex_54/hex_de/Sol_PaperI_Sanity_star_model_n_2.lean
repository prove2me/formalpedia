-- Prove2me | solution 2 for PaperI.Sanity.star_model_n
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:10:58.327638+00:00
-- url     : https://prove2.me/submissions/f426a35e-be36-44c5-984d-785eb4c40b1a

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
theorem solution : (Split.ofEquiv star eStar).n = 4 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
