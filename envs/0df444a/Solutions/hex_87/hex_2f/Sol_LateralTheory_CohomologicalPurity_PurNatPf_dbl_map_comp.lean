-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.PurNatPf.dbl_map_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:47:13.594665+00:00
-- url     : https://prove2.me/submissions/9ca236a4-1882-4648-9a59-79708d0835c3

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_62.hex_85.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurNatPf
import Theorems.hex_4f.hex_1f.Thm_LateralTheory_CohomologicalPurity_PurNatPf_inl_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open LateralTheory.CohomologicalPurity.PurNatPf
open PurPf
namespace LateralTheory.CohomologicalPurity.PurNatPf
theorem _root_.solution {P'' P' P : Arrow Spc} (α : P'' ⟶ P') (β : P' ⟶ P) :
    dbl.map α ≫ dbl.map β = dbl.map (α ≫ β) := by
  apply pushout.hom_ext
  · change dbl.inl _ ≫ _ = dbl.inl _ ≫ _
    rw [← Category.assoc, inl_map, Category.assoc, inl_map, inl_map, Arrow.comp_right, Category.assoc]
  · change dbl.inr _ ≫ _ = dbl.inr _ ≫ _
    rw [← Category.assoc, dbl.inr_map, Category.assoc, dbl.inr_map, dbl.inr_map, Arrow.comp_right, Category.assoc]
end LateralTheory.CohomologicalPurity.PurNatPf
