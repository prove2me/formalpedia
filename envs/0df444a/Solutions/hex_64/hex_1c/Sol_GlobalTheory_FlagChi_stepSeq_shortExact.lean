-- Prove2me | solution 1 for GlobalTheory.FlagChi.stepSeq_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:43:23.233655+00:00
-- url     : https://prove2.me/submissions/27349681-c508-4c17-b8f5-c077ed91e6c5

import Mathlib
import Definitions.hex_3e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepInclStepProj
import Definitions.hex_cb.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepSequenceShortExact
import Theorems.hex_0c.hex_4d.Thm_Formalism_DivisionValues_stepC
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_92.hex_09.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_coord_zero
import Theorems.hex_29.hex_92.Thm_GlobalTheory_AbLaw_SecBC_sec_ext
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_2d.hex_ce.Thm_GlobalTheory_AbLaw_Seesaw_sec_ext
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_fd.hex_d7.Thm_GlobalTheory_AmpleLocal_sec_ext
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_e7.hex_a8.Thm_GlobalTheory_DualExact_exact_of_locally
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_ec.hex_d1.Thm_GlobalTheory_Frames_NonzeroGenerates_sec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_05.hex_65.Thm_GlobalTheory_GenericFibreSections_sec_ext
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_b9.hex_09.Thm_GlobalTheory_Moduli_LevelAction_sec_ext
import Theorems.hex_d4.hex_31.Thm_GlobalTheory_NormTheta_sec_ext
import Theorems.hex_e7.hex_60.Thm_GlobalTheory_OneBasis_UnifLoc_sec_ext
import Theorems.hex_1d.hex_ad.Thm_GlobalTheory_QCoh_mono_of_locally_app_injective
import Theorems.hex_e8.hex_34.Thm_GlobalTheory_Reg_LiftUnique_vec
import Theorems.hex_32.hex_d0.Thm_GlobalTheory_Reg_TieUniq_sec_ext
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_95.hex_fc.Thm_GlobalTheory_SS_StalkGlue_sec_ext
import Theorems.hex_c5.hex_e6.Thm_GlobalTheory_SecAlg_sec_ext
import Theorems.hex_ce.hex_57.Thm_GlobalTheory_SecGlue_sec_ext
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_03.hex_4b.Thm_GlobalTheory_TorsionZero_sec_ext
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ac.hex_21.Thm_GlobalTheory_UU_SchurComp_sec_ext
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_23.hex_12.Thm_GlobalTheory_ZH_WtPart_sec_ext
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_5c.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_mem_of_cover
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.FlagChi Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlagChi
namespace GlobalTheory.FlagChi
theorem _root_.solution : ∀ (Z : Scheme.{0}) [IsIntegral Z] (N : ℕ)
    (M : Matrix (Fin N) (Fin N) Z.functionField) (l : Fin N) (L : LB Z)
    (r : L.ι → Z.functionFieldˣ) (hr : IsRatSec L r), L.IsLB → Epi (stepProj M l hr) →
    (stepSeq M l hr).ShortExact := by
  intro Z _ N M l L r hr hL hepi
  refine ShortComplex.ShortExact.mk' ?_ ?_ hepi
  · refine DualExact.exact_of_locally _ fun V x hx => ⟨V, le_rfl, hx, fun t ht => ?_⟩
    have hmem : vec t ∈ vsec (stepC M l) V := by
      intro h y hy
      have hq : genVec h (vec t) ∈ quotC M l L r y := vec_mem t h y hy
      obtain ⟨c, hc⟩ := Semi.LB.mem_of_cover hL (genericPoint Z)
      have e := fnOf_coord_vproj L r (coordFn M l) hr
        (fun x w (hw : w ∈ quotC M l L r x) c hc => (show RegAt x (coordFn M l w * r c) from hw.2 c hc)) t c ⟨h, hc⟩
      have ht' : (stepProj M l hr).app V t = 0 := ht
      rw [stepProj] at ht'
      rw [ht', LB.coord_zero, map_zero, coordFn_apply] at e
      have hl : (M *ᵥ genVec h (vec t)) l = 0 := by
        rcases mul_eq_zero.1 e.symm with h0 | h0
        · exact h0
        · exact absurd h0 (Units.ne_zero _)
      intro k hk
      rcases eq_or_lt_of_le hk with hk' | hk'
      · have : k = l := Fin.ext hk'.symm
        rw [this]; exact hl
      · exact hq.1 k hk'
    exact ⟨mk (vec t) hmem, sec_ext rfl⟩
  · refine QCoh.mono_of_locally_app_injective _ fun W x hx => ⟨W, hx, le_rfl, fun s u e => ?_⟩
    apply sec_ext
    have := congrArg vec e
    exact this
end GlobalTheory.FlagChi
