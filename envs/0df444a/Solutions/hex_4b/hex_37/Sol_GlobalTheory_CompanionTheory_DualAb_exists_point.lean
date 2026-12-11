-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualAb.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T05:00:24.461506+00:00
-- url     : https://prove2.me/submissions/ec386288-102d-41a2-8839-fbe63d97c5af

import Mathlib
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_05.hex_13.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_LineBundleSpreadsOut
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LineBundleIsoDescendsToSubringOfFinset
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TheoremOfCubeTwoProjectiveFactors
import Definitions.hex_5f.hex_a8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsPointOfIsAffine
import Theorems.hex_2d.hex_15.Thm_GlobalTheory_CompanionTheory_DualAb_point_ext
import Theorems.hex_fc.hex_c3.Thm_GlobalTheory_CompanionTheory_DualAb_cls_eq_evc
import Theorems.hex_62.hex_15.Thm_GlobalTheory_CompanionTheory_DualAb_isAdditive_ev
import Theorems.hex_c2.hex_c5.Thm_GlobalTheory_CompanionTheory_DualAb_surjective_snd
import Theorems.hex_07.hex_a2.Thm_GlobalTheory_CompanionTheory_DualAb_exists_point_of_isAffine
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7c.hex_e3.Thm_GlobalTheory_AbDual_IsAdditive_evc_one
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_5f.hex_ce.Thm_GlobalTheory_AbDual_lift_left_snd
import Theorems.hex_ba.hex_42.Thm_GlobalTheory_AbDual_pull_evc
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_e9.hex_fa.Thm_GlobalTheory_BirigidLift_evc_of_cls
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_85.hex_28.Thm_GlobalTheory_CoverGlue_covers
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_0c.hex_f5.Thm_GlobalTheory_CubeGlue_triv_of_locally_triv
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_22.hex_b2.Thm_GlobalTheory_ExpUnique_point_ext
import Theorems.hex_25.hex_34.Thm_GlobalTheory_FixedPoint_point_ext
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_fa.hex_3a.Thm_GlobalTheory_HolHom_point_ext
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_79.hex_10.Thm_GlobalTheory_OnePoint_point_ext
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_hom_ext
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_ec.hex_91.Thm_GlobalTheory_Spread_point_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ee.Thm_GlobalTheory_TorsionZero_point_ext
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_15.hex_af.Thm_GlobalTheory_TorusToProper_point_ext
import Theorems.hex_0e.hex_d4.Thm_GlobalTheory_TripleDescent_lift_left_snd
import Theorems.hex_21.hex_45.Thm_GlobalTheory_UT_CoefUnit_point_ext
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c2.hex_e7.Thm_GlobalTheory_UU_UnitRigid_point_ext
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual CompanionTheory.ObstructionTrivialLocus
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualAb
variable {R : Type} [CommRing R] [IsNoetherianRing R] {A B : Over (Sp R)} [GrpObj A] [GrpObj B]
namespace GlobalTheory.CompanionTheory.DualAb
theorem _root_.solution (hA : IsAbelianScheme A) {P : LB (A ⊗ B).left} (hP : P.IsLB) (a₁ : IsAdditive P)
    (a₂ : IsAdditive (swap P)) (r : RightZero A B P) (U : UnivNoeth A B P) {T : Over (Sp R)}
    {M : LB (A ⊗ T).left} (hM : M.IsLB) (hadd : IsAdditive M) :
    ∃ x : T ⟶ B, cls M hM = evc hP (fst A T) (snd A T ≫ x) := by
  let 𝒰 := T.left.affineCover
  let Ti : ∀ i, Over (Sp R) := fun i ↦ Over.mk (𝒰.f i ≫ T.hom)
  let j : ∀ i, Ti i ⟶ T := fun i ↦ Over.homMk (𝒰.f i) rfl
  have hN : ∀ i, (ev M (fst A (Ti i)) (snd A _ ≫ j i)).IsLB := fun i ↦ pull_isLB hM _
  have loc : ∀ i, ∃ x : Ti i ⟶ B, cls _ (hN i) = evc hP (fst A _) (snd A _ ≫ x) := fun i ↦ by
    haveI : IsAffine (Ti i).left := inferInstanceAs (IsAffine (𝒰.X i))
    exact exists_point_of_isAffine hA hP U (hN i) (isAdditive_ev hM hadd _)
  choose x hx using loc
  have val : ∀ i {Y : Over (Sp R)} (a : Y ⟶ A) (t : Y ⟶ Ti i), evc hM a (t ≫ j i) = evc hP a (t ≫ x i) :=
    fun i Y a t ↦ (GlobalTheory.BirigidLift.evc_of_cls hM (hN i) rfl a t).symm.trans
      (GlobalTheory.BirigidLift.evc_of_cls hP (hN i) (hx i) a t)
  have ov : ∀ i i', pullback.fst (𝒰.f i) (𝒰.f i') ≫ (x i).left = pullback.snd (𝒰.f i) (𝒰.f i') ≫ (x i').left := by
    intro i i'
    let W : Over (Sp R) := Over.mk (pullback.fst (𝒰.f i) (𝒰.f i') ≫ 𝒰.f i ≫ T.hom)
    let a : W ⟶ Ti i := Over.homMk (pullback.fst _ _) rfl
    let b : W ⟶ Ti i' := Over.homMk (pullback.snd _ _) (by
      show pullback.snd (𝒰.f i) (𝒰.f i') ≫ 𝒰.f i' ≫ T.hom = pullback.fst (𝒰.f i) (𝒰.f i') ≫ 𝒰.f i ≫ T.hom
      rw [← Category.assoc, ← pullback.condition, Category.assoc])
    have hab : a ≫ j i = b ≫ j i' := Over.OverMorphism.ext pullback.condition
    have e := point_ext hP a₂ r (x := a ≫ x i) (x' := b ≫ x i') (by
      rw [← Category.assoc, ← Category.assoc, ← val, ← val, Category.assoc, Category.assoc, hab])
    exact congrArg (fun q ↦ q.left) e
  let x₀ : T.left ⟶ B.left := 𝒰.glueMorphisms (fun i ↦ (x i).left) ov
  have hx₀ : ∀ i, 𝒰.f i ≫ x₀ = (x i).left := fun i ↦ 𝒰.ι_glueMorphisms _ ov i
  let X : T ⟶ B := Over.homMk x₀ (𝒰.hom_ext _ _ fun i ↦ by
    show 𝒰.f i ≫ x₀ ≫ B.hom = 𝒰.f i ≫ T.hom
    rw [reassoc_of% hx₀ i]
    exact Over.w (x i))
  have hX : ∀ i, j i ≫ X = x i := fun i ↦ Over.OverMorphism.ext (hx₀ i)
  refine ⟨X, ?_⟩
  obtain ⟨L, hL, hd⟩ := cls_surj (cls M hM - evc hP (fst A T) (snd A T ≫ X))
  have h0 : Triv L := by
    refine GlobalTheory.CubeGlue.triv_of_locally_triv hL (snd A T).left (lift (1 : T ⟶ A) (𝟙 T)).left
      ((lift_left_snd _ _).trans (Over.id_left _)) (surjective_snd hA) ?_ ?_
    · refine (cls_eq_zero_iff (pull_isLB hL _)).1 ?_
      rw [cls_pull hL, hd, map_sub, cls_eq_evc hM, pull_evc, pull_evc, lift_fst,
        lift_snd_assoc, lift_snd, hadd.evc_one hM, a₁.evc_one hP, sub_zero]
    · intro z
      let i := 𝒰.idx z
      let V := (𝒰.f i).opensRange
      refine ⟨V, 𝒰.covers z, ?_⟩
      let W := (snd A T).left ⁻¹ᵁ V
      have hl : Set.range (W.ι ≫ (snd A T).left) ⊆ Set.range (𝒰.f i) := by
        rintro _ ⟨y, rfl⟩
        exact y.2
      let l := IsOpenImmersion.lift (𝒰.f i) (W.ι ≫ (snd A T).left) hl
      have hfac : l ≫ 𝒰.f i = W.ι ≫ (snd A T).left := IsOpenImmersion.lift_fac _ _ _
      let Wo : Over (Sp R) := Over.mk (W.ι ≫ (A ⊗ T).hom)
      let w : Wo ⟶ A ⊗ T := Over.homMk W.ι rfl
      let t₀ : Wo ⟶ Ti i := Over.homMk l (by
        show l ≫ 𝒰.f i ≫ T.hom = W.ι ≫ (A ⊗ T).hom
        rw [← Category.assoc, hfac, Category.assoc]
        exact congrArg (W.ι ≫ ·) (Over.w (snd A T)))
      have ht : t₀ ≫ j i = w ≫ snd A T := Over.OverMorphism.ext hfac
      refine (cls_eq_zero_iff (pull_isLB hL _)).1 ?_
      rw [cls_pull hL, hd]
      show CechPic.pull w.left _ = 0
      rw [map_sub, cls_eq_evc hM, pull_evc, pull_evc, ← Category.assoc w, ← ht, Category.assoc, hX, val, sub_self]
  rw [← sub_eq_zero, ← hd]
  exact (cls_eq_zero_iff hL).2 h0
end GlobalTheory.CompanionTheory.DualAb
