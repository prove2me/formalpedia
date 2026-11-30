-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.EquivalenceOfExcision.gM_fold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:44:25.92791+00:00
-- url     : https://prove2.me/submissions/22928a17-4801-41c1-9eba-262be23ef895

import Definitions.hex_98.hex_c8.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcLevelPf
import Definitions.hex_61.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEqvOfExcPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC AlgebraicGeometry CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.EquivalenceOfExcision
variable (R : Type) [CommRing R]
variable {P' P : Arrow Spc} (φ : P' ⟶ P)
open LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.EquivalenceOfExcision
theorem _root_.solution : gM φ ≫ dbl.fold P = rr φ := by
  apply pushout.hom_ext
  · show (pushout.inl _ _ ≫ gM φ) ≫ dbl.fold P = pushout.inl _ _ ≫ rr φ
    erw [pushout.inl_desc, pushout.inl_desc, Category.assoc, pushout.inl_desc, Category.comp_id]
  · show (pushout.inr _ _ ≫ gM φ) ≫ dbl.fold P = pushout.inr _ _ ≫ rr φ
    erw [pushout.inr_desc, pushout.inr_desc, pushout.inr_desc]
end LateralTheory.CohomologicalPurity.EquivalenceOfExcision
