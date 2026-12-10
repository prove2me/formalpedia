-- Prove2me | solution 1 for GlobalTheory.AbDual.IsCorrForm.perfect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T05:44:54.996301+00:00
-- url     : https://prove2.me/submissions/e253a2ef-5afb-459a-bd10-89a346160bdd

import Mathlib
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_22.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChernExistsUniqueAndIso
import Definitions.hex_60.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationCrystalFormAdjointConjAction
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationFormIsotropicFiltration
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Theorems.hex_f9.hex_8e.Thm_GlobalTheory_AbDual_push_one
import Theorems.hex_0e.hex_a1.Thm_GlobalTheory_AbDual_push_push
import Theorems.hex_b3.hex_66.Thm_GlobalTheory_AbDual_IsCorrForm_isPolForm
import Theorems.hex_4a.hex_78.Thm_GlobalTheory_AbDual_smooth_prod
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_a6.Thm_GlobalTheory_AbDual_IsPerfect_kTriv
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_2f.hex_81.Thm_GlobalTheory_ChartBaseChange_push_one
import Theorems.hex_14.hex_fc.Thm_GlobalTheory_CoverOpCompat_push_one
import Theorems.hex_df.hex_d8.Thm_GlobalTheory_DeRham_push_mem_Fil
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_22.hex_f2.Thm_GlobalTheory_PolAdjoint_pullOver_one
import Theorems.hex_c0.hex_f3.Thm_GlobalTheory_PolExistsRing_mem_of_annihilates_dual
import Theorems.hex_73.hex_bf.Thm_GlobalTheory_Published_AbelianDeRham_Free_prim
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_77.hex_a6.Thm_GlobalTheory_ShapePull_push_id
import Theorems.hex_43.hex_1b.Thm_GlobalTheory_SharpAdjoint_push_id
import Theorems.hex_9a.hex_e2.Thm_GlobalTheory_SharpFamRel_push_id
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_38.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_tensor
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory.PolAdjoint (pullOver_one)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbDual
variable {R R' : Type} [CommRing R] [CommRing R'] {I : Ideal R} {I' : Ideal R'} {S S' : Scheme.{0}}
variable {κ : DividedPowers I} {t : S ⟶ Sp R} {A B : Over S} [GrpObj A] [GrpObj B]
  {κ' : DividedPowers I'} {t' : S' ⟶ Sp R'} {A' B' : Over S'} [GrpObj A'] [GrpObj B']
open GlobalTheory.Published
variable {A B : Over (Sp R)} [GrpObj A] [GrpObj B] {g g' : ℕ}
namespace GlobalTheory.AbDual
namespace IsCorrForm
theorem _root_.solution (H : AbelianDeRham) (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom)
    (hB : IsAbelianScheme B) (hg' : SmoothOfRelativeDimension g' B.hom) {P : LB (A ⊗ B).left}
    (hP : IsPerfect A B P) {φ : HdR A →ₗ[R] HdR B →ₗ[R] R} (hφ : IsCorrForm (dp0 R) (𝟙 _) A B P φ) :
    φ.IsPerfPair ∧ (∀ x, x ∈ Fil A ↔ ∀ y ∈ Fil B, φ x y = 0) ∧ ∀ y, y ∈ Fil B ↔ ∀ x ∈ Fil A, φ x y = 0 := by
  have hAB := AbelianSchemeGerms.isAbelianScheme_tensor A B hA hB
  have gAB := smooth_prod hg hg'
  obtain ⟨ψ, hψ, e⟩ := hφ.isPolForm
  obtain ⟨iso, perf⟩ := H.2.2.2.2 R _ _ hAB gAB P hP.isLB ψ hψ
  have perf := perf hP.kTriv
  obtain ⟨_, _, hrk⟩ := AbelianDeRham.Free.prim H.1 hAB gAB
  obtain ⟨-, ⟨N, hN⟩, _, _, hF⟩ := H.2.1 R _ _ hAB gAB
  have lag := PolExistsRing.mem_of_annihilates_dual ψ (PrimitiveSubmodule (A ⊗ B)) N hN _ hrk hF iso
  have a₁ : ∀ x, push (dp0 R) (𝟙 _) (fst A B) (push (dp0 R) (𝟙 _) (inl A B) x) = x := fun x ↦ by
    rw [push_push _ _ _ (lift_fst _ _), push_id]; rfl
  have a₂ : ∀ x, push (dp0 R) (𝟙 _) (snd A B) (push (dp0 R) (𝟙 _) (inl A B) x) = 0 := fun x ↦ by
    rw [push_push _ _ _ (lift_snd _ _), push_one]; rfl
  have b₁ : ∀ y, push (dp0 R) (𝟙 _) (fst A B) (push (dp0 R) (𝟙 _) (inr A B) y) = 0 := fun x ↦ by
    rw [push_push _ _ _ (lift_fst _ _), push_one]; rfl
  have b₂ : ∀ y, push (dp0 R) (𝟙 _) (snd A B) (push (dp0 R) (𝟙 _) (inr A B) y) = y := fun x ↦ by
    rw [push_push _ _ _ (lift_snd _ _), push_id]; rfl
  have l : ∀ x Y, ψ (push (dp0 R) (𝟙 _) (inl A B) x) Y = φ x (push (dp0 R) (𝟙 _) (snd A B) Y) := fun x Y ↦ by
    rw [e, a₁, a₂, map_zero, sub_zero]
  have r : ∀ X y, ψ X (push (dp0 R) (𝟙 _) (inr A B) y) = φ (push (dp0 R) (𝟙 _) (fst A B) X) y := fun X y ↦ by
    rw [e, b₁, b₂, map_zero, LinearMap.zero_apply, sub_zero]
  refine ⟨⟨⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun k ↦ ?_⟩,
    ⟨(injective_iff_map_eq_zero _).2 fun y hy ↦ ?_, fun k ↦ ?_⟩⟩,
    fun x ↦ ⟨fun hx y hy ↦ ?_, fun hx ↦ ?_⟩, fun y ↦ ⟨fun hy x hx ↦ ?_, fun hy ↦ ?_⟩⟩
  · rw [← a₁ x, (injective_iff_map_eq_zero _).1 perf.bijective_left.1 (push (dp0 R) (𝟙 _) (inl A B) x)
      (LinearMap.ext fun Y ↦ by rw [l, hx]; rfl), map_zero]
  · obtain ⟨X, hX⟩ := perf.bijective_left.2 (k ∘ₗ push (dp0 R) (𝟙 _) (snd A B))
    exact ⟨_, LinearMap.ext fun y ↦ by rw [← r, hX, LinearMap.comp_apply, b₂]⟩
  · rw [← b₂ y, (injective_iff_map_eq_zero _).1 perf.bijective_right.1 (push (dp0 R) (𝟙 _) (inr A B) y)
      (LinearMap.ext fun X ↦ (r X y).trans (LinearMap.congr_fun hy _)), map_zero]
  · obtain ⟨Y, hY⟩ := perf.bijective_right.2 (k ∘ₗ push (dp0 R) (𝟙 _) (fst A B))
    exact ⟨_, LinearMap.ext fun x ↦ (l x Y).symm.trans ((LinearMap.congr_fun hY _).trans (congrArg k (a₁ x)))⟩
  · rw [← b₂ y, ← l]
    exact iso _ (push_mem_Fil _ hx) _ (push_mem_Fil _ hy)
  · rw [← a₁ x]
    exact push_mem_Fil _ (lag _ fun Y hY ↦ (l x Y).trans (hx _ (push_mem_Fil _ hY)))
  · rw [← b₂ y, ← l]
    exact iso _ (push_mem_Fil _ hx) _ (push_mem_Fil _ hy)
  · rw [← b₂ y]
    refine push_mem_Fil _ (lag _ fun X hX ↦ ?_)
    rw [e, b₁, b₂, map_zero, LinearMap.zero_apply, hy _ (push_mem_Fil _ hX), sub_zero]
end IsCorrForm
end GlobalTheory.AbDual
