-- Prove2me | solution 1 for GlobalTheory.DegRec.degAt_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:36:32.668515+00:00
-- url     : https://prove2.me/submissions/460b38b8-2f04-4b82-8009-f9d4a39ae0b1

import Mathlib
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSectionCycleFormulaProjectiveStatement
import Definitions.hex_12.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSectionDivisorPullbackGeneric
import Definitions.hex_0c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFibreProjectiveCurve
import Definitions.hex_01.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalDegreeEqOrderSum
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_4e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterNumRedCloPull
import Theorems.hex_95.hex_34.Thm_GlobalTheory_DegRec_charZero_iff
import Theorems.hex_e0.hex_16.Thm_GlobalTheory_DegRec_charZero_ratFibre
import Theorems.hex_d1.hex_2f.Thm_GlobalTheory_DegRec_isIntegral_ratFibre
import Theorems.hex_b6.hex_5f.Thm_P2M_GlobalTheory_DegRec_red__genericPoint_4aafa6b43a7b
import Theorems.hex_b8.hex_2e.Thm_GlobalTheory_DegRec_degAt_eq
import Theorems.hex_46.hex_21.Thm_GlobalTheory_DegRec_range_eq_closure
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_8e.hex_66.Thm_GlobalTheory_EndData_map_fst
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_84.hex_62.Thm_GlobalTheory_InterModel_interNumRed_eq_interNumOn
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_9b.hex_78.Thm_GlobalTheory_RatDegZeros_fst_genericPoint
import Theorems.hex_15.hex_b5.Thm_GlobalTheory_RatDegZeros_isIso_stalkMap_and_injective
import Theorems.hex_34.hex_b4.Thm_GlobalTheory_RatDegZeros_mem_range_fst
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_ad.hex_19.Thm_GlobalTheory_Vert_VertDiv_cls_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_c7.hex_14.Thm_GlobalTheory_interNum_congr_cls
import Theorems.hex_cd.hex_62.Thm_GlobalTheory_ratFibre_isPullback_map
import Theorems.hex_a9.hex_72.Thm_GlobalTheory_ratFibre_map_fst
import Theorems.hex_8f.hex_56.Thm_GlobalTheory_ratFibre_map_snd
import Theorems.hex_72.hex_2d.Thm_P2M_GlobalTheory_appTop_algebra_OfHom_f12e8b287be4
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
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_pull



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.VdmRec
open GlobalTheory GlobalTheory.DegRec
variable {k : Type} [CommRing k] {X Y : Scheme.{0}}
namespace GlobalTheory.DegRec
theorem _root_.solution (p : X ⟶ Sp k) [IsProper (p ≫ spMap (Int.castRingHom k))] {L : LB X} (hL : L.IsLB) (x : ratFibre p)
    (n : ℕ) : degAt p L (ratFibre.fst p x) n = interNumRed ℚ (clo x) fun _ : Fin n => L.pull (ratFibre.fst p) := by
  set i := redι (clo (ratFibre.fst p x)) with hi
  have hg : i (genericPoint _) = ratFibre.fst p x := redι_genericPoint _
  have hc : CharZero ((Scheme.IdealSheafData.vanishingIdeal (clo (ratFibre.fst p x))).subscheme.residueField
      (genericPoint _)) := by
    rw [← charZero_iff i, hg, charZero_iff]
    exact charZero_ratFibre p x
  obtain ⟨y, -⟩ := RatDegZeros.mem_range_fst k _ (i ≫ p) _ hc
  have : Nonempty (ratFibre (i ≫ p)) := ⟨y⟩
  have := isIntegral_ratFibre (i ≫ p)
  have : IsClosedImmersion (ratFibre.map p i) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (ratFibre.isPullback_map p i) inferInstance
  have hux : ratFibre.map p i (genericPoint _) = x := by
    apply (RatDegZeros.isIso_stalkMap_and_injective k X p).2
    rw [← Scheme.Hom.comp_apply, ratFibre.map_fst, Scheme.Hom.comp_apply, RatDegZeros.fst_genericPoint, hg]
  have hr : Set.range (ratFibre.map p i) = clo x := by rw [range_eq_closure, hux]; rfl
  rw [degAt_eq p hL, InterModel.interNumRed_eq_interNumOn _ (ratFibre.map p i) _ hr,
    interNumOn_eq_interNum_pull (appTop_algebraΓOfHom _ _ (ratFibre.map_snd p i)) (fun _ => pull_isLB hL _)]
  refine interNum_congr_cls ℚ _ (fun _ => pull_isLB (pull_isLB hL _) _) (fun _ => pull_isLB (pull_isLB hL _) _)
    fun _ => ?_
  rw [cls_pull (pull_isLB hL _), cls_pull (pull_isLB hL _), cls_pull hL, cls_pull hL, ← pull_comp, ← pull_comp,
    ratFibre.map_fst]
end GlobalTheory.DegRec
