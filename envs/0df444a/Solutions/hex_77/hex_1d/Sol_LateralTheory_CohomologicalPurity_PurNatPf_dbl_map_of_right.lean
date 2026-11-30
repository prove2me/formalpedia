-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.PurNatPf.dbl_map_of_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:47:16.296442+00:00
-- url     : https://prove2.me/submissions/bfe27e75-6c0a-45c8-90d5-7b7344ad2eee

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
theorem _root_.solution {P : Arrow Spc} (ψ : P ⟶ P) (h : ψ.right = 𝟙 _) : dbl.map ψ = 𝟙 _ := by
  apply pushout.hom_ext
  · change dbl.inl _ ≫ _ = dbl.inl _ ≫ _
    rw [inl_map, h, Category.id_comp, Category.comp_id]
  · change dbl.inr _ ≫ _ = dbl.inr _ ≫ _
    rw [dbl.inr_map, h, Category.id_comp, Category.comp_id]
end LateralTheory.CohomologicalPurity.PurNatPf
