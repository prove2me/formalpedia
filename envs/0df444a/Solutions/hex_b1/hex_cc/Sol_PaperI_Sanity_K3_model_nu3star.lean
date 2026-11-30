-- Prove2me | solution 1 for PaperI.Sanity.K3_model_nu3star
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:09:39.967229+00:00
-- url     : https://prove2.me/submissions/189c9247-6c31-446d-846b-6fb6b8cd9933

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
public import Theorems.hex_e0.hex_86.Thm_PaperI_Sanity_K3_hcl
public import Theorems.hex_54.hex_24.Thm_PaperI_Sanity_K3_hind
public import Theorems.hex_dc.hex_0e.Thm_PaperI_Sanity_K3_fracPackingNumber
public import Theorems.hex_8c.hex_8b.Thm_PaperI_Split_ofEquiv_nu3star_eq


set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
namespace PaperI.Sanity
theorem _root_.solution : (Split.ofEquiv (⊤ : SimpleGraph (Fin 3)) eK3).nu3star = 1 := by
  rw [Split.ofEquiv.nu3star_eq K3_hcl K3_hind, K3_fracPackingNumber]
end PaperI.Sanity
