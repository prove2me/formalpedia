-- Prove2me | solution 1 for GlobalTheory.Mum.Spread.exists_pullU_eq_of_isOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:08:34.550239+00:00
-- url     : https://prove2.me/submissions/c4e7acd0-72b0-41cb-a058-40d08c6599bb

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ee.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EndoLbIsoSymmetryHypothesisExtendNormalModel
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_a5.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechPicardGlueFiniteDisjointCover
import Definitions.hex_9e.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechLineBundleAmbientOfOpenImmersion
import Definitions.hex_4a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineBundlePullOfIsLineBundleOnOpen
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_e6.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionTranslatesCoverSemiAbelianStatement
import Definitions.hex_4b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBundleExtensionTranslateOpenStatement
import Definitions.hex_5f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricallyIntegralOpen
import Theorems.hex_4a.hex_02.Thm_GlobalTheory_Mum_Spread_geometricallyIntegral_open
import Theorems.hex_ae.hex_10.Thm_GlobalTheory_Mum_Spread_exists_pullU_eq
import Theorems.hex_e7.hex_b3.Thm_GlobalTheory_Mum_Spread_gm_restr
import Theorems.hex_ba.hex_66.Thm_GlobalTheory_Mum_Spread_isLB_restr
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5c.hex_53.Thm_GlobalTheory_CechPic_Glue_gm_extUnit
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_7e.hex_52.Thm_GlobalTheory_DualOpen_Milnor_of_isPullback
import Theorems.hex_ae.hex_a3.Thm_GlobalTheory_ExtendLineBundle_unit_ext
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_05.hex_59.Thm_GlobalTheory_GenericExtend_gm_res_pullU
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_8b.hex_5c.Thm_GlobalTheory_LinDescent_FunctionsAreInvariants_unit_ext
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_hom_ext
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_3f.hex_d5.Thm_GlobalTheory_SS_StalkDer_gm_res
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_3e.hex_38.Thm_GlobalTheory_exists_pullU_eq
import Theorems.hex_ee.hex_d3.Thm_GlobalTheory_gm_res_pullU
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_e5.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_inj
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Spread
open GlobalTheory.CechPic GlobalTheory.PicGlue GlobalTheory.GenericExtend
namespace GlobalTheory.Mum.Spread
theorem _root_.solution {X U P : Scheme.{0}} [IsLocallyNoetherian X] [GlobalTheory.IsNormalScheme X] (j : U ⟶ X)
    [IsPreimmersion j] [Flat j] [IsDominant j] [QuasiCompact j] (p : P ⟶ X) [Smooth p] [GeometricallyIntegral p]
    {e : X ⟶ P} (he : e ≫ p = 𝟙 X) {V : P.Opens} (hV : ∀ x, e x ∈ V) {N : LB P} (hN : IsOn V N)
    {eU : U ⟶ pullback p j} (w : eU ≫ pullback.fst p j = j ≫ e) (hπ : eU ≫ pullback.snd p j = 𝟙 U)
    {τ : ∀ a, Γ(pullback p j, pullback.fst p j ⁻¹ᵁ N.U a)ˣ} (hτ : Compat N _ τ) {ρ : ∀ a, Γ(X, e ⁻¹ᵁ N.U a)ˣ}
    (hρ : ∀ (Z : Scheme.{0}) (κ : Z ⟶ U) (z : Z) (a : N.ι), e (j (κ z)) ∈ N.U a →
      gm (κ ≫ eU) z (pullback.fst p j ⁻¹ᵁ N.U a) (τ a) = gm (κ ≫ j) z (e ⁻¹ᵁ N.U a) (ρ a)) (a : N.ι) :
    ∃ σ : Γ(P, N.U a)ˣ, pullU (pullback.fst p j) _ σ = τ a := by
  let e' : X ⟶ V.toScheme := IsOpenImmersion.lift V.ι e (by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, hV x⟩, rfl⟩)
  have he' : e' ≫ V.ι = e := IsOpenImmersion.lift_fac _ _ _
  have he'' : e' ≫ V.ι ≫ p = 𝟙 X := by rw [reassoc_of% he', he]
  have := geometricallyIntegral_open p V e' he''
  let J := pullback.fst p j
  let J' := pullback.fst (V.ι ≫ p) j
  let ψ : pullback (V.ι ≫ p) j ⟶ pullback p j :=
    pullback.lift (J' ≫ V.ι) (pullback.snd _ _) (by rw [Category.assoc]; exact pullback.condition)
  have hψ : ψ ≫ J = J' ≫ V.ι := pullback.lift_fst _ _ _
  have hψ' : ψ ≫ pullback.snd p j = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hp : IsPullback J' ψ V.ι J :=
    IsPullback.of_bot (by rw [hψ']; exact IsPullback.of_hasPullback _ _) hψ.symm (IsPullback.of_hasPullback p j)
  have : IsOpenImmersion ψ := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hp inferInstance
  let eU' : U ⟶ pullback (V.ι ≫ p) j := pullback.lift (j ≫ e') (𝟙 U) (by
    rw [Category.assoc, he'', Category.comp_id, Category.id_comp])
  have w' : eU' ≫ J' = j ≫ e' := pullback.lift_fst _ _ _
  have hπ' : eU' ≫ pullback.snd _ _ = 𝟙 U := pullback.lift_snd _ _ _
  have heψ : eU' ≫ ψ = eU := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hψ, reassoc_of% w', he', w]
    · rw [Category.assoc, hψ', hπ', hπ]
  have l₁ : ∀ a, J' ⁻¹ᵁ (restr V N).U a ≤ ψ ⁻¹ᵁ J ⁻¹ᵁ N.U a := fun a ↦ by
    rw [← Scheme.Hom.comp_preimage ψ, hψ]; exact le_rfl
  have l₁' : ∀ a, ψ ⁻¹ᵁ J ⁻¹ᵁ N.U a ≤ J' ⁻¹ᵁ (restr V N).U a := fun a ↦ by
    rw [← Scheme.Hom.comp_preimage ψ, hψ]; exact le_rfl
  have l₂ : ∀ a, e' ⁻¹ᵁ (restr V N).U a ≤ e ⁻¹ᵁ N.U a := fun a ↦ by
    rw [← he']; exact le_rfl
  obtain ⟨σ, hσ⟩ := exists_pullU_eq j (V.ι ≫ p) he'' (isLB_restr hN) w' hπ'
    (τ := fun a ↦ res (l₁ a) (pullU ψ _ (τ a))) (ρ := fun a ↦ res (l₂ a) (ρ a))
    (fun Z r z a b ha hb ↦ by
      rw [gm_res_pullU r ψ z (l₁ a) ha, gm_res_pullU r ψ z (l₁ b) hb, hτ Z (r ≫ ψ) z a b (l₁ a ha) (l₁ b hb),
        gm_restr V N (r ≫ J') z a b ha hb, Category.assoc, Category.assoc, hψ])
    (fun Z κ z a ha ↦ by
      have ha' : (κ ≫ eU') z ∈ J' ⁻¹ᵁ (restr V N).U a := by
        change ((κ ≫ eU') ≫ J') z ∈ (restr V N).U a
        rw [Category.assoc, w']
        exact ha
      rw [gm_res_pullU (κ ≫ eU') ψ z (l₁ a) ha', gm_res (κ ≫ j) z (l₂ a) ha, Category.assoc, heψ]
      exact hρ Z κ z a (l₂ a ha)) a
  have l₃ : N.U a ≤ V.ι ''ᵁ (restr V N).U a := fun x hx ↦ ⟨⟨x, hN.le a hx⟩, hx, rfl⟩
  refine ⟨res l₃ (Glue.extUnit V.ι _ σ), unit_ext fun q hq ↦ ?_⟩
  obtain ⟨q', rfl⟩ : q ∈ Set.range ψ := by
    obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback hp ⟨J q, hN.le a hq⟩ q rfl
    exact ⟨z, hz⟩
  refine gm_inj ψ q' hq hq ?_
  have hq' : J' q' ∈ (restr V N).U a := l₁' a hq
  rw [gm_pull ψ J q' _ hq, hψ, gm_res (J' ≫ V.ι) q' l₃ hq', Glue.gm_extUnit V.ι _ σ J' q' hq']
  have := congrArg (gm (𝟙 _) q' _) hσ
  rwa [gm_pull (𝟙 _) J' q' _ hq', gm_res_pullU (𝟙 _) ψ q' (l₁ a) hq', Category.id_comp, Category.id_comp] at this
end GlobalTheory.Mum.Spread
