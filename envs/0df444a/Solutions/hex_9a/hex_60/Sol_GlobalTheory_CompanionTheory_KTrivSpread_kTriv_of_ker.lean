-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KTrivSpread.kTriv_of_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:17:41.266221+00:00
-- url     : https://prove2.me/submissions/7c1e74c8-5414-4348-910a-feb763beaedf

import Mathlib
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_97.hex_38.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_ExistsModelAbelianLb
import Definitions.hex_f1.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_ExistsFgSmoothOfRelativeDimension
import Definitions.hex_52.hex_33.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_AbelianSchemeModelBaseChangeSubalgebra
import Definitions.hex_4b.hex_db.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_ImportsExtra
import Definitions.hex_c7.hex_59.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_ImportsFurther
import Definitions.hex_13.hex_1b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_AbelianSchemeSpreadsOut
import Definitions.hex_f6.hex_01.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_KTrivModelOfTrivLocus
import Theorems.hex_7f.hex_d9.Thm_GlobalTheory_CompanionTheory_KTrivSpread_evc_lam
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_17.hex_c1.Thm_GlobalTheory_AbDual_cls_ev
import Theorems.hex_de.hex_bb.Thm_GlobalTheory_AbDual_exists_pull_eq_zero
import Theorems.hex_13.hex_81.Thm_GlobalTheory_AbDual_lift_left_fst
import Theorems.hex_5f.hex_ce.Thm_GlobalTheory_AbDual_lift_left_snd
import Theorems.hex_08.hex_59.Thm_GlobalTheory_AbDual_pull_eq_zero_of_mem
import Theorems.hex_aa.hex_49.Thm_GlobalTheory_AbDual_pull_translDiff
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_4a.hex_b1.Thm_GlobalTheory_BundleForm_lam_comm
import Theorems.hex_c1.hex_d0.Thm_GlobalTheory_BundleForm_lam_one_left
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_df.hex_93.Thm_GlobalTheory_CechPic_lam_comm
import Theorems.hex_24.hex_ed.Thm_GlobalTheory_CechPic_lam_one_left
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CechPic_pull_lam
import Theorems.hex_e9.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Approx_isAbelianScheme_pullback
import Theorems.hex_6f.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_Approx_isIso_app_of_isAbelianScheme
import Theorems.hex_2b.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Approx_triv_of_section_of_locally_triv
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_69.hex_da.Thm_GlobalTheory_DeRham_IsPolForm_pull_comp
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_14.hex_0d.Thm_GlobalTheory_PrimitiveOverValuationRing_pull_eq_zero_of_mem
import Theorems.hex_a9.hex_05.Thm_GlobalTheory_PrincipalIntegral_pull_translDiff
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_dd.hex_81.Thm_GlobalTheory_SharpAdjoint_isLB_linComb
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_e9.hex_b8.Thm_GlobalTheory_ThickIso_lam_comm
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_45.hex_13.Thm_GlobalTheory_TripleDescent_lift_left_fst
import Theorems.hex_0e.hex_d4.Thm_GlobalTheory_TripleDescent_lift_left_snd
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual CompanionTheory.ObstructionTrivialLocus
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTrivSpread
open GlobalTheory.CompanionTheory.Ar.Approx
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
namespace GlobalTheory.CompanionTheory.KTrivSpread
theorem _root_.solution (hA : IsAbelianScheme A) {L : LB A.left} (hL : L.IsLB)
    (H : ∀ (T : Over S) (y : T ⟶ A), Triv (ev (abelian₂ A L) (fst A T) (snd A T ≫ y)) → y = 1) : Out.KTriv A L := by
  intro R _ t x hx
  have := hA.comm
  refine H (Over.mk t) x ?_
  have hP : (abelian₂ A L).IsLB := LB.isLB_linComb hL _ _
  have hD : (Out.translDiff A L x).IsLB := LB.isLB_linComb hL _ _
  have hM := pull_isLB hP (lift (fst A (Over.mk t)) (snd A (Over.mk t) ≫ x)).left
  have hcM : cls _ hM = lam (cls L hL) (fst A (Over.mk t)) (snd A (Over.mk t) ≫ x) := by
    rw [cls_ev hP, evc_lam hL]
  refine triv_of_section_of_locally_triv _ _ (snd A (Over.mk t)).left (lift (1 : Over.mk t ⟶ A) (𝟙 _)).left
    (by rw [lift_left_snd]; rfl) ?_ _ hM ?_ ?_
  · exact fun U ↦ isIso_app_of_isAbelianScheme _ ((Over.pullback t).obj A) (isAbelianScheme_pullback A hA t) U
  · refine (cls_eq_zero_iff (pull_isLB hM _)).1 ?_
    rw [cls_pull hM, hcM, pull_lam, lift_fst, lam_one_left]
  · intro p₀
    obtain ⟨V, hV, hc⟩ := hx p₀
    obtain ⟨V', hV', hz⟩ := exists_pull_eq_zero
      (CechPic.pull x.left (cls L hL) - CechPic.pull (1 : Over.mk t ⟶ A).left (cls L hL)) p₀
    refine ⟨V ⊓ V', ⟨hV, hV'⟩, (cls_eq_zero_iff (pull_isLB hM _)).1 ?_⟩
    have e₁ := pull_translDiff hL x hD (snd A (Over.mk t)) (fst A (Over.mk t))
    have e₂ : cls _ hM = CechPic.pull (lift (snd A (Over.mk t)) (fst A (Over.mk t))).left (cls _ hD) -
        CechPic.pull (snd A (Over.mk t)).left
          (CechPic.pull x.left (cls L hL) - CechPic.pull (1 : Over.mk t ⟶ A).left (cls L hL)) := by
      rw [hcM, lam_comm, e₁, lam, map_sub, ← pull_comp, ← pull_comp, ← Over.comp_left, ← Over.comp_left,
        MonObj.comp_one]
      abel
    have z₁ : CechPic.pull ((fst (Over.mk t) A).left ⁻¹ᵁ V).ι (cls _ hD) = 0 := by
      rw [← cls_pull hD _ (pull_isLB hD _)]
      exact (cls_eq_zero_iff (pull_isLB hD _)).2 hc
    rw [cls_pull hM, e₂, map_sub, ← pull_comp, ← pull_comp]
    rw [pull_eq_zero_of_mem _ _ ?_ z₁, pull_eq_zero_of_mem V' _ ?_ hz, sub_zero]
    · exact fun z ↦ z.2.2
    · intro z
      have w : (lift (snd A (Over.mk t)) (fst A (Over.mk t))).left ≫ (fst (Over.mk t) A).left =
          (snd A (Over.mk t)).left := lift_left_fst _ _
      exact (congrArg (fun q ↦ q z.1 ∈ V) w).mpr z.2.1
end GlobalTheory.CompanionTheory.KTrivSpread
