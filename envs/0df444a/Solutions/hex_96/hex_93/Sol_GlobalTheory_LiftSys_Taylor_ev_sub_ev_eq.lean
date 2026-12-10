-- Prove2me | solution 1 for GlobalTheory.LiftSys.Taylor.ev_sub_ev_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T10:48:29.509391+00:00
-- url     : https://prove2.me/submissions/173f4daf-4af0-4dfd-9f85-b768312719ac

import Mathlib
import Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleFirstOrderTaylorSqZero
import Theorems.hex_70.hex_75.Thm_GlobalTheory_LiftSys_Taylor_derP_apply
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_a2.hex_66.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_triv
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_9b.hex_28.Thm_GlobalTheory_CompRat_FixedConst_ev_comp
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_6f.hex_5a.Thm_GlobalTheory_Cris_Form_ev_sq
import Theorems.hex_23.hex_5c.Thm_GlobalTheory_Cris_ev_comp
import Theorems.hex_81.hex_15.Thm_GlobalTheory_Cris_ev_sq
import Theorems.hex_3d.hex_eb.Thm_GlobalTheory_CubicUnit_ev_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_d4.hex_e6.Thm_GlobalTheory_ExtLB_ev_comp
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_ca.hex_15.Thm_GlobalTheory_KS_PtDual_ev_comp
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_hom_ext
import Theorems.hex_1d.hex_99.Thm_GlobalTheory_QuasiAffineTorus_ev_comp
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_98.hex_bb.Thm_GlobalTheory_UT_SymFrame_GRep_triv
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_98.hex_0f.Thm_GlobalTheory_ZJ_GenericWt_ev_comp
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.LiftSys GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LiftSys GlobalTheory.LiftSys.Taylor
attribute [local instance] opModule isCentralScalar_kaehler isScalarTower_kaehler
namespace GlobalTheory.LiftSys.Taylor
theorem _root_.solution : ∀ (R R₀ : Type) [CommRing R] [CommRing R₀] (I : Ideal R) (hI : I ^ 2 = 0) (π : R →+* R₀)
    (hπ : Function.Surjective π) (hk : RingHom.ker π = I) (X₀ : Scheme.{0}) (s₀ : X₀ ⟶ Sp R₀),
    ∀ (S S' : Sys I π s₀) (U V : AffOp X₀),
    (∃ Q : S.thickObj hI U ⟶ (redMor hI hk s₀).obj (Thick.triv (Sec s₀ U.unop.1) (affPt s₀ U.unop)
        (affPt_w s₀ U.unop)), ∀ b, Q.φ b = S.p U b) ∧
    ∀ (Q : S.thickObj hI U ⟶ (redMor hI hk s₀).obj (Thick.triv (Sec s₀ U.unop.1) (affPt s₀ U.unop)
        (affPt_w s₀ U.unop))), (∀ b, Q.φ b = S.p U b) →
    ∀ (α β : S.thickObj hI U ⟶ S'.thickObj hI V) (θ : Ω[Sec s₀ U.unop.1⁄R₀] →+ S'.F.obj V),
    IsTheta I (S.p U) α.φ β.φ θ → ∀ f : Z1 (O (divided₂ hI) (s₀ ≫ spMap π)),
    ev f β - ev f α = θ (connForm ((redMor hI hk s₀).coef.pullbackOneCocycle f) (affPt s₀ U.unop) (affPt_w s₀ U.unop) -
      D R₀ (Sec s₀ U.unop.1) (ev f Q : Sec s₀ U.unop.1)) := by
  intro R R₀ _ _ I hI π _ hk X₀ s₀ S S' U V
  refine ⟨⟨redHom S U hk, fun _ ↦ rfl⟩, ?_⟩
  intro Q hQ α β θ hθ f
  let mi := (redMor hI hk s₀).functor.map ((diagExt R₀ (Sec s₀ U.unop.1)).secHom (affPt_w s₀ U.unop)
    (diagExt R₀ (Sec s₀ U.unop.1)).i fun _ ↦ rfl)
  let md := (redMor hI hk s₀).functor.map ((diagExt R₀ (Sec s₀ U.unop.1)).secHom (affPt_w s₀ U.unop)
    (diagSec R₀ (Sec s₀ U.unop.1)) (fst_derSec _))
  let ψ := psiHom α β θ hθ
  have k1 := ev_sq f (inlHom S hI U) (chiHom S U hk) Q mi fun c ↦ by
    rw [hQ]; rfl
  have k2 := ev_sq f (derHom S hI U) (chiHom S U hk) Q md fun c ↦ by
    rw [hQ]
    refine TrivSqZeroExt.ext ?_ ?_
    · change S.p U (derSec (derP S U) c).fst = (diagSec R₀ (Sec s₀ U.unop.1) (S.p U c)).fst
      rw [fst_derSec, fst_derSec]
    · change (show Ω[Sec s₀ U.unop.1⁄R₀] from (derSec (derP S U) c).snd) =
        (diagSec R₀ (Sec s₀ U.unop.1) (S.p U c)).snd
      rw [snd_derSec, snd_derSec]; rfl
  have k3 := ev_sq f (inlHom S hI U) (fstHom S hI U) (derHom S hI U) (fstHom S hI U) fun c ↦
    (fst_derSec (derP S U) c).symm
  have e1 : ev f β = ψ.φ (ev f (inlHom S hI U)) + ev f ψ := by
    rw [← ev_comp]
    congr 1
    refine Thick.hom_ext fun b ↦ ?_
    change β.φ b = β.φ b + θ 0
    rw [map_zero, add_zero]
  have e2 : ev f α = ψ.φ (ev f (derHom S hI U)) + ev f ψ := by
    rw [← ev_comp]
    congr 1
    refine Thick.hom_ext fun b ↦ ?_
    change α.φ b = β.φ (derSec (derP S U) b).fst + θ (show Ω[Sec s₀ U.unop.1⁄R₀] from (derSec (derP S U) b).snd)
    rw [fst_derSec, snd_derSec, derP_apply, hθ.der]
    abel
  have hc : connForm ((redMor hI hk s₀).coef.pullbackOneCocycle f) (affPt s₀ U.unop) (affPt_w s₀ U.unop) =
      (ev f mi - ev f md).snd := rfl
  have hA : ev f (inlHom S hI U) - ev f (derHom S hI U) = TrivSqZeroExt.inr
      (show M S U from connForm ((redMor hI hk s₀).coef.pullbackOneCocycle f) (affPt s₀ U.unop) (affPt_w s₀ U.unop) -
        D R₀ (Sec s₀ U.unop.1) (ev f Q : Sec s₀ U.unop.1)) := by
    ext
    · change (ev f (inlHom S hI U)).fst - (ev f (derHom S hI U)).fst = 0
      change (ev f (inlHom S hI U)).fst + ev f (fstHom S hI U) =
        (ev f (derHom S hI U)).fst + ev f (fstHom S hI U) at k3
      rw [add_left_inj] at k3
      rw [k3, sub_self]
    · have l1 := congrArg TrivSqZeroExt.snd k1
      have l2 := congrArg TrivSqZeroExt.snd k2
      change (show Ω[Sec s₀ U.unop.1⁄R₀] from (ev f (inlHom S hI U)).snd) + TrivSqZeroExt.snd (ev f (chiHom S U hk)) =
        (0 : Ω[Sec s₀ U.unop.1⁄R₀]) + TrivSqZeroExt.snd (ev f mi) at l1
      change (show Ω[Sec s₀ U.unop.1⁄R₀] from (ev f (derHom S hI U)).snd) + TrivSqZeroExt.snd (ev f (chiHom S U hk)) =
        (diagSec R₀ (Sec s₀ U.unop.1) (ev f Q : Sec s₀ U.unop.1)).snd + TrivSqZeroExt.snd (ev f md) at l2
      rw [show (diagSec R₀ (Sec s₀ U.unop.1) (ev f Q : Sec s₀ U.unop.1)).snd =
        D R₀ (Sec s₀ U.unop.1) (ev f Q : Sec s₀ U.unop.1) from snd_derSec _ _] at l2
      change (show Ω[Sec s₀ U.unop.1⁄R₀] from (ev f (inlHom S hI U)).snd) -
        (show Ω[Sec s₀ U.unop.1⁄R₀] from (ev f (derHom S hI U)).snd) = _
      rw [hc]
      change (show Ω[Sec s₀ U.unop.1⁄R₀] from (ev f (inlHom S hI U)).snd) -
        (show Ω[Sec s₀ U.unop.1⁄R₀] from (ev f (derHom S hI U)).snd) =
        (TrivSqZeroExt.snd (ev f mi) - TrivSqZeroExt.snd (ev f md)) - D R₀ (Sec s₀ U.unop.1) (ev f Q : Sec s₀ U.unop.1)
      have key : ∀ a b c d e q : Ω[Sec s₀ U.unop.1⁄R₀], a + e = 0 + c → b + e = q + d → a - b = c - d - q :=
        fun a b c d e q h1 h2 ↦ by linear_combination (norm := abel1) h1 - h2
      exact key _ _ _ _ _ _ l1 l2
  rw [e1, e2, add_sub_add_right_eq_sub, ← map_sub, hA]
  change β.φ 0 + θ _ = _
  rw [map_zero, zero_add]
  rfl
end GlobalTheory.LiftSys.Taylor
