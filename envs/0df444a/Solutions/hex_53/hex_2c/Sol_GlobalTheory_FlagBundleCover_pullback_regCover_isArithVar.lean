-- Prove2me | solution 1 for GlobalTheory.FlagBundleCover.pullback_regCover_isArithVar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:41:58.441086+00:00
-- url     : https://prove2.me/submissions/19880c9d-ee70-4056-97a9-838360ebc12a

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularCoverOfAlterationStatement
import Definitions.hex_55.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFlag
import Definitions.hex_42.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleBaseChangeStatement
import Definitions.hex_0a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSmoothRelativeDimensionStatement
import Definitions.hex_f2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProjectionSurjectiveStatement
import Definitions.hex_b2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleTotalSpaceIrreducibleStatement
import Definitions.hex_a1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProjectiveOverBaseStatement
import Definitions.hex_ef.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrullDimSmoothSurjectiveTotalStatement
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_54.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePullbackCoverIntegral
import Theorems.hex_14.hex_28.Thm_Formalism_L2_Col_GSD_Iso_dim_eq
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_aa.hex_29.Thm_GlobalTheory_AHWeil_dim_eq
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_IsArithVar_isLocallyNoetherian
import Theorems.hex_d1.hex_ef.Thm_GlobalTheory_IsLatticeEmb_finite
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_LevelGroup_Grp_finite
import Theorems.hex_e1.hex_03.Thm_GlobalTheory_LocLift_dim_eq
import Theorems.hex_bc.hex_5b.Thm_GlobalTheory_PPAS_IsHodge_flat
import Theorems.hex_62.hex_52.Thm_GlobalTheory_PosBaseChange_dim_eq
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_da.hex_95.Thm_GlobalTheory_SectionRing_isDomain
import Theorems.hex_d5.hex_1b.Thm_GlobalTheory_SemiAbTorsionCount_dim_eq
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_0d.hex_f5.Thm_GlobalTheory_T_flag_bundle_base_change
import Theorems.hex_03.hex_ba.Thm_GlobalTheory_T_flag_bundle_projection_surjective
import Theorems.hex_ac.hex_fb.Thm_GlobalTheory_T_flag_bundle_projective_over_base
import Theorems.hex_96.hex_d1.Thm_GlobalTheory_T_flag_bundle_smooth_relative_dimension
import Theorems.hex_81.hex_08.Thm_GlobalTheory_T_flag_bundle_total_space_irreducible
import Theorems.hex_d0.hex_24.Thm_GlobalTheory_T_krull_dim_smooth_surjective_total
import Theorems.hex_9f.hex_77.Thm_GlobalTheory_TopOfFamily_isLocallyNoetherian
import Theorems.hex_00.hex_00.Thm_GlobalTheory_UU_PreU_dim_eq
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_9d.hex_02.Thm_GlobalTheory_ZH_FormCount_dim_eq
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced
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
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_12.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_finite
import Theorems.hex_4f.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_isDomain
import Theorems.hex_02.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_eq
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundleCover
namespace GlobalTheory.FlagBundleCover
theorem _root_.solution : ∀ (k : Type) [CommRing k] (B Y : Scheme.{0}) [IsIntegral B] [IsIntegral Y] (q : B ⟶ Sp k) (p : Y ⟶ Sp k) (D : ℕ), IsArithVar q 1 → IsArithVar p D → ∀ (π : Y ⟶ B), π ≫ q = p → ∀ (ι : Type) [Fintype ι] (E : ι → B.Modules) (r : ι → ℕ), (∀ a, VB.IsVB (E a) (r a)) → ∀ (fl : ∀ a, Vert.Flag ((Scheme.Modules.pullback π).obj (E a)) (r a)), IsFlagBundle π E r fl → ∀ C : RegCover q, IsIntegral (Limits.pullback π C.ρ) ∧ IsArithVar (Limits.pullback.fst π C.ρ ≫ p) D ∧ π (genericPoint Y) = genericPoint B := by
  intro k _ B Y _ _ q p D hq hp π hπ ι _ E r hE fl hfl C
  have hreg := C.reg
  haveI : IsLocallyNoetherian B := hq.isLocallyNoetherian
  haveI : IsLocallyNoetherian C.Y := hreg.toIsArithVar.isLocallyNoetherian
  haveI : IsNoetherianRing k := hq.isNoetherianRing
  have hs : Function.Surjective π := GlobalTheory.T.flag_bundle_projection_surjective B Y π ι E r fl hE hfl
  haveI hsm : SmoothOfRelativeDimension (∑ a, r a * (r a - 1) / 2) π := GlobalTheory.T.flag_bundle_smooth_relative_dimension B Y π ι E r fl hE hfl
  have hE' : ∀ a, VB.IsVB ((Scheme.Modules.pullback C.ρ).obj (E a)) (r a) := fun a => (hE a).pullback C.ρ
  have hfl' := GlobalTheory.T.flag_bundle_base_change B Y C.Y π ι E r fl hfl C.ρ
  haveI hsm' : SmoothOfRelativeDimension (∑ a, r a * (r a - 1) / 2) (Limits.pullback.snd π C.ρ) :=
    GlobalTheory.T.flag_bundle_smooth_relative_dimension _ _ _ ι _ r _ hE' hfl'
  have hs' : Function.Surjective (Limits.pullback.snd π C.ρ) := GlobalTheory.T.flag_bundle_projection_surjective _ _ _ ι _ r _ hE' hfl'
  haveI : IrreducibleSpace (Limits.pullback π C.ρ : Scheme.{0}) := GlobalTheory.T.flag_bundle_total_space_irreducible _ _ _ ι _ r _ hE' hfl'
  haveI : Smooth (Limits.pullback.snd π C.ρ) := SmoothOfRelativeDimension.smooth (∑ a, r a * (r a - 1) / 2) _
  haveI : IsReduced (Limits.pullback π C.ρ) := GlobalTheory.isReduced_of_smooth_of_isReduced (Limits.pullback.snd π C.ρ)
  haveI hint : IsIntegral (Limits.pullback π C.ρ) := isIntegral_of_irreducibleSpace_of_isReduced _
  have e : Limits.pullback.fst π C.ρ ≫ p = Limits.pullback.snd π C.ρ ≫ C.ρ ≫ q := by
    rw [← hπ, ← Category.assoc, Limits.pullback.condition, Category.assoc]
  refine ⟨hint, ⟨hp.isDomain, hp.finite, hint, ?_, ?_, ?_⟩, ?_⟩
  · rw [e]
    exact GlobalTheory.T.flag_bundle_projective_over_base k C.Y _ (C.ρ ≫ q) _ ι _ r _ hreg.isProjOver hE' hfl'
  · rw [e, Category.assoc]
    haveI := hreg.flat
    infer_instance
  · have h1 := GlobalTheory.T.krull_dim_smooth_surjective_total B Y π (∑ a, r a * (r a - 1) / 2) 1 hs hq.dim_eq
    have h2 := GlobalTheory.T.krull_dim_smooth_surjective_total C.Y _ (Limits.pullback.snd π C.ρ) (∑ a, r a * (r a - 1) / 2) 1 hs' hreg.dim_eq
    rw [h2, ← h1]
    exact hp.dim_eq
  · have hg : IsGenericPoint (π (genericPoint Y)) (⊤ : Set B) := by
      have h1 := genericPoint_spec Y
      show closure {π (genericPoint Y)} = ⊤
      refine eq_top_iff.2 fun b _ => ?_
      obtain ⟨y, rfl⟩ := hs b
      have hy : y ∈ closure {genericPoint Y} := by rw [h1.def]; trivial
      exact map_mem_closure π.continuous hy (by intro z hz; rw [Set.mem_singleton_iff.1 hz]; rfl)
    exact hg.eq (genericPoint_spec B)
end GlobalTheory.FlagBundleCover
