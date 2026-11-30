-- Prove2me | solution 1 for PaperI.Sanity.star_bridge_edgeCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:10:35.842191+00:00
-- url     : https://prove2.me/submissions/17b7ce68-44d5-4d11-8029-ab18ec8bac5c

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
public import Theorems.hex_83.hex_13.Thm_PaperI_Sanity_star_hcl
public import Theorems.hex_d4.hex_eb.Thm_PaperI_Sanity_star_hind
public import Theorems.hex_e7.hex_a1.Thm_PaperI_Split_edgeCount_eq
public import Theorems.hex_0d.hex_6b.Thm_PaperI_Split_ofEquiv_edgeCount_eq


set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
namespace PaperI.Sanity
theorem _root_.solution :
    (Split.ofEquiv star eStar).edgeCount = star.edgeFinset.card :=
  Split.ofEquiv.edgeCount_eq star_hcl star_hind
end PaperI.Sanity
