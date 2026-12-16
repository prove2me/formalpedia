-- Prove2me | solution 1 for GlobalTheory.TorRef.hasToricChart_of_genIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:41:45.067914+00:00
-- url     : https://prove2.me/submissions/3b52288a-6c67-4168-80ae-dc6ad3b717c9

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_b1.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkIdComapOfAffine
import Definitions.hex_c4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmpStOfSabExtNormalSt
import Definitions.hex_4c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SabExtNormalStOfHomExtNormalSt
import Definitions.hex_68.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenImmersionQuasiFiniteLocusOfIsIntegral
import Definitions.hex_0a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VanishingIdealComapOfIsOpenImmersion
import Definitions.hex_8b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsEtaleCompletionCompOpenImmersion
import Definitions.hex_5b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabDescentOfFieldExtension
import Definitions.hex_87.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricChartsOfIso
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LevelCover_sab_cancel
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_LevelCover_sab_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_6b.hex_d3.Thm_GlobalTheory_MemberEt_isEtaleCompletion_comp_openImmersion
import Theorems.hex_df.hex_2a.Thm_GlobalTheory_ModelRelCompare_isDedFrac_in_use
import Theorems.hex_4d.hex_6a.Thm_GlobalTheory_ModelRelCompare_normal_genericFibre
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_d9.hex_02.Thm_GlobalTheory_Points_PtsOver_map_map
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_7c.hex_59.Thm_GlobalTheory_TorRef_cmpSt_of_sabExtNormalSt
import Theorems.hex_51.hex_be.Thm_GlobalTheory_TorRef_sabExtNormalSt_of_homExtNormalSt
import Theorems.hex_44.hex_eb.Thm_GlobalTheory_Toroidal_mem_genBd
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_75.hex_d1.Thm_GlobalTheory_VanStalk_stalkId_comap
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_0f.hex_7f.Thm_GlobalTheory_homExtNormal
import Theorems.hex_05.hex_5b.Thm_GlobalTheory_vanishingIdeal_comap_of_isOpenImmersion
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_e4.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Out_InhTate_map_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H)
    (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (RingHom.id c.F)) (Z : GMod Xo c) (e : gen Y ≅ gen Z),
    Y.jQ ≫ e.hom = Z.jQ → (∀ x ∈ genBd Y, HasToricChart Y x) → ∀ x ∈ genBd Z, HasToricChart Z x := by
  intro E _ _ _ H D l Xo c Y Z e hjQ hY x hx
  have hZY : Z.jQ ≫ e.inv = Y.jQ := by rw [← hjQ, Category.assoc, Iso.hom_inv_id, Category.comp_id]

  have hbd : ∀ w : gen Y, e.hom w ∈ genBd Z ↔ w ∈ genBd Y := by
    intro w
    rw [mem_genBd, mem_genBd, not_iff_not]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      rw [← hZY, Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      rfl
    · rintro ⟨z, rfl⟩
      exact ⟨z, by rw [← hjQ, Scheme.Hom.comp_apply]⟩
  have hxe : e.hom (e.inv x) = x := by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  obtain ⟨k, hk, m, d, ξ, t, P, γ, hξ, h1, h2, h3, ⟨μ⟩, h5, h6, h7⟩ :=
    hY (e.inv x) (by rw [← hbd, hxe]; exact hx)

  obtain ⟨t₀, n₁, n₂, -⟩ := cmpSt_of_sabExtNormalSt (sabExtNormalSt_of_homExtNormalSt homExtNormal) E H D l Xo c
    c.F (𝓞 c.F) (RingHom.id c.F) (algebraMap (𝓞 c.F) c.F) Y Z e.inv hZY
    (GlobalTheory.ModelRelCompare.normal_genericFibre Z (GlobalTheory.ModelRelCompare.isDedFrac_in_use c).1).1
  obtain ⟨a, -⟩ := GlobalTheory.LevelCover.sab_cancel n₂ μ (ξ ≫ e.hom) (by rw [Category.assoc, e.hom_inv_id_assoc])
  obtain ⟨b, -⟩ := GlobalTheory.LevelCover.sab_comp a n₁ (e := (ξ ≫ e.hom) ≫ genι Z) rfl

  have hcomap : (genBdIdeal Z).comap e.hom = genBdIdeal Y :=
    GlobalTheory.vanishingIdeal_comap_of_isOpenImmersion (gen Y) (gen Z) e.hom (genBd Z) (genBd Y) fun w => (hbd w).symm
  refine ⟨k, hk, m, d, ξ ≫ e.hom, t, P, γ, ?_, ?_, ?_, ?_, ⟨b⟩, h5, h6, h7⟩
  · change e.hom (ξ _) = x
    rw [hξ, hxe]
  · exact GlobalTheory.MemberEt.isEtaleCompletion_comp_openImmersion _ _ e.hom _ ξ h1
  · have h2' := h2
    rw [← hcomap, GlobalTheory.VanStalk.stalkId_comap, Ideal.map_map] at h2'
    rw [Scheme.stalkClosedPointTo_comp]
    exact h2'
  · intro p
    rw [Scheme.Hom.comp_apply, hbd]
    exact h3 p
end GlobalTheory.TorRef
