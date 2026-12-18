-- Prove2me | solution 1 for GlobalTheory.Vert.Model.fnFld_closure_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:48:55.684822+00:00
-- url     : https://prove2.me/submissions/0400e853-e8da-46fc-887d-df07ac7a3303

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_91.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldMapCompCongr
import Definitions.hex_4b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelFunctionFieldTrdegEqRelDimStatement
import Definitions.hex_47.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegCompositumLeStatement
import Definitions.hex_56.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackResidueFieldsGenerateStatement
import Definitions.hex_cd.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedImmersionResidueFieldSurjectiveStatement
import Definitions.hex_e4.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeDimClosedImmersionProduct
import Theorems.hex_5d.hex_7c.Thm_GlobalTheory_Vert_Model_residueFieldMap_comp_apply_eq
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_2d.hex_d9.Thm_GlobalTheory_T_closedImmersion_residueField_surjective
import Theorems.hex_42.hex_0d.Thm_GlobalTheory_T_pullback_residue_fields_generate
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model
namespace GlobalTheory.Vert.Model
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (B B₁ B₂ Z : GlobalTheory.Vert.Model O) (f₁ : GlobalTheory.Vert.Model.Hom B₁ B) (f₂ : GlobalTheory.Vert.Model.Hom B₂ B)
    (h₁ : GlobalTheory.Vert.Model.Hom Z B₁) (h₂ : GlobalTheory.Vert.Model.Hom Z B₂) (w : h₁.f ≫ f₁.f = h₂.f ≫ f₂.f),
    IsClosedImmersion (pullback.lift h₁.f h₂.f w) →
      Subfield.closure (Set.range h₁.fnMap ∪ Set.range h₂.fnMap) = ⊤ := by
  intro O _ _ _ B B₁ B₂ Z f₁ f₂ h₁ h₂ w hi
  set ι := pullback.lift h₁.f h₂.f w
  set η := genericPoint Z.X
  have hsurj := GlobalTheory.T.closedImmersion_residueField_surjective _ _ ι η
  have hgen := GlobalTheory.T.pullback_residue_fields_generate _ _ _ f₁.f f₂.f (ι η)
  have hle : Subfield.closure
      (Set.range ((pullback.fst f₁.f f₂.f).residueFieldMap (ι η)).hom ∪
        Set.range ((pullback.snd f₁.f f₂.f).residueFieldMap (ι η)).hom) ≤
      (Subfield.closure (Set.range h₁.fnMap ∪ Set.range h₂.fnMap)).comap
        (ι.residueFieldMap η).hom := by
    have hp₁ : (pullback.fst f₁.f f₂.f) (ι η) = genericPoint B₁.X := by
      rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
      exact h₁.map_genericPoint
    have hp₂ : (pullback.snd f₁.f f₂.f) (ι η) = genericPoint B₂.X := by
      rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
      exact h₂.map_genericPoint
    refine Subfield.closure_le.2 ?_
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · refine Subfield.subset_closure (Or.inl ⟨(B₁.X.residueFieldCongr hp₁).hom x, ?_⟩)
      exact (residueFieldMap_comp_apply_eq ι _ h₁.f (pullback.lift_fst _ _ _) η _
        h₁.map_genericPoint hp₁ x).symm
    · refine Subfield.subset_closure (Or.inr ⟨(B₂.X.residueFieldCongr hp₂).hom x, ?_⟩)
      exact (residueFieldMap_comp_apply_eq ι _ h₂.f (pullback.lift_snd _ _ _) η _
        h₂.map_genericPoint hp₂ x).symm
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨u, rfl⟩ := hsurj z
  exact hle (hgen ▸ Subfield.mem_top u)
end GlobalTheory.Vert.Model
