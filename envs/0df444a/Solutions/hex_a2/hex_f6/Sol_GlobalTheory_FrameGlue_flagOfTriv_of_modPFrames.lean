-- Prove2me | solution 1 for GlobalTheory.FrameGlue.flagOfTriv_of_modPFrames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:05:53.001484+00:00
-- url     : https://prove2.me/submissions/efaa39a9-f76f-42bc-b7d7-8324e8fe7fed

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsAtOfNorms
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_37.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowOfFramesTriv
import Definitions.hex_c7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModpFramesPowerSectionsLift
import Theorems.hex_92.hex_09.Thm_GlobalTheory_FrameGlue_PullEv_regAt_ev
import Theorems.hex_ca.hex_10.Thm_GlobalTheory_FrameGlue_PullEv_ev_eq_zero
import Theorems.hex_84.hex_96.Thm_GlobalTheory_FrameGlue_PullEv_ev_mul
import Theorems.hex_f2.hex_dc.Thm_GlobalTheory_FrameGlue_PullEv_ev_sub
import Theorems.hex_4b.hex_e4.Thm_GlobalTheory_FrameGlue_PullEv_val_evu
import Theorems.hex_43.hex_ff.Thm_GlobalTheory_FrameGlue_PullEv_unitAt_evu
import Theorems.hex_31.hex_d7.Thm_GlobalTheory_FrameGlue_PullEv_evu_inv
import Theorems.hex_6b.hex_c6.Thm_GlobalTheory_FrameGlue_PullEv_evu_div
import Theorems.hex_ad.hex_82.Thm_GlobalTheory_FrameGlue_PullEv_unitAt_units_pow
import Theorems.hex_a7.hex_75.Thm_GlobalTheory_FrameGlue_PullEv_evu_pow
import Theorems.hex_6e.hex_58.Thm_GlobalTheory_FrameGlue_PullEv_exists_lift
import Theorems.hex_05.hex_6e.Thm_GlobalTheory_FrameGlue_PullEv_not_isUnit_of_eq_zero
import Theorems.hex_6c.hex_43.Thm_GlobalTheory_FrameGlue_PullEv_isEqn_divOfCharts
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_d3.hex_11.Thm_Formalism_HC_Der_exists_lift
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e1.hex_ff.Thm_GlobalTheory_AbelianImage_exists_lift
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_39.hex_49.Thm_GlobalTheory_AlgTower_exists_lift
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_ce.hex_de.Thm_GlobalTheory_CMSpreadCompare_exists_lift
import Theorems.hex_c8.hex_79.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_nsmul
import Theorems.hex_83.hex_b5.Thm_GlobalTheory_Cartier_Presents_toPic_eq
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_6c.hex_f1.Thm_GlobalTheory_ChowHt_IsChowFormCycle_nsmul
import Theorems.hex_1f.hex_70.Thm_GlobalTheory_CosetCrit_exists_lift
import Theorems.hex_32.hex_77.Thm_GlobalTheory_CoverGlue_exists_lift
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_CoverNorm_Norms_congr
import Theorems.hex_da.hex_c6.Thm_GlobalTheory_CubicUnit_ev_mul
import Theorems.hex_e2.hex_03.Thm_GlobalTheory_CxPts_ev_mul
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_36.hex_37.Thm_GlobalTheory_Degen_FormOnto_exists_lift
import Theorems.hex_34.hex_39.Thm_GlobalTheory_DenseBasis_exists_lift
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_20.hex_c1.Thm_GlobalTheory_Ex_ArcLift_exists_lift
import Theorems.hex_61.hex_6c.Thm_GlobalTheory_Ex_QStr_exists_lift
import Theorems.hex_cb.hex_7d.Thm_GlobalTheory_Ex_RecPeriods_exists_lift
import Theorems.hex_00.hex_bd.Thm_GlobalTheory_Ex_StepInh_exists_lift
import Theorems.hex_7d.hex_6c.Thm_GlobalTheory_ExtLB_exists_lift
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_06.hex_9b.Thm_GlobalTheory_FibreLinInd_exists_lift
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_5f.hex_f5.Thm_GlobalTheory_FlagTan_exists_lift
import Theorems.hex_da.hex_59.Thm_GlobalTheory_FormPoly_ev_mul
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_96.hex_7f.Thm_GlobalTheory_FormalLog_ev_mul
import Theorems.hex_87.hex_12.Thm_GlobalTheory_FormalLog_ev_sub
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_6d.hex_5e.Thm_GlobalTheory_FrameCmp_exists_lift
import Theorems.hex_02.hex_f5.Thm_GlobalTheory_FrameEval_ChartCover_exists_lift
import Theorems.hex_6f.hex_e9.Thm_GlobalTheory_FrameGen_exists_lift
import Theorems.hex_4a.hex_6b.Thm_GlobalTheory_FrameLift_exists_lift
import Theorems.hex_4c.hex_b3.Thm_GlobalTheory_Frames_ChartCover_exists_lift
import Theorems.hex_ae.hex_ff.Thm_GlobalTheory_Frames_Glue_exists_lift
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_e1.hex_06.Thm_GlobalTheory_FullDescent_exists_lift
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_87.hex_3a.Thm_GlobalTheory_GenericExtend_exists_lift
import Theorems.hex_ad.hex_ec.Thm_GlobalTheory_GenericHom_exists_lift
import Theorems.hex_95.hex_63.Thm_GlobalTheory_GenericPol_exists_lift
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_e5.hex_34.Thm_GlobalTheory_GroupGlue_exists_lift
import Theorems.hex_66.hex_54.Thm_GlobalTheory_HasFields_exists_lift
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_36.hex_a0.Thm_GlobalTheory_HeckeTate_ev_sub
import Theorems.hex_17.hex_38.Thm_GlobalTheory_IdemSupport_ev_mul
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardFourierShortSpan_StdFourier_unit
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_27.hex_94.Thm_GlobalTheory_IsSymplecticBasis_exists_lift
import Theorems.hex_4c.hex_ff.Thm_GlobalTheory_IsoDesc_exists_lift
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_ba.hex_3c.Thm_GlobalTheory_LN_ArcClause_exists_lift
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_15.hex_45.Thm_GlobalTheory_Member_Arch_exists_lift
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_2d.hex_dd.Thm_GlobalTheory_Models_Cpt_Above_exists_lift
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_12.hex_24.Thm_GlobalTheory_OneBasis_Calc_exists_lift
import Theorems.hex_57.hex_25.Thm_GlobalTheory_OneBasis_Places_exists_lift
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_53.hex_30.Thm_GlobalTheory_PointDescent_exists_lift
import Theorems.hex_a9.hex_21.Thm_GlobalTheory_PointQuot_exists_lift
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_4f.hex_e8.Thm_GlobalTheory_PolyNorm_ev_mul
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_ee.hex_70.Thm_GlobalTheory_ProjVar_Var_nef_nsmul
import Theorems.hex_3f.hex_34.Thm_GlobalTheory_PsiAbelian_regAt_ev
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_4f.hex_b9.Thm_GlobalTheory_QuasiAffineTorus_exists_lift
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_80.hex_3a.Thm_GlobalTheory_RelExp_exists_lift
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_a2.hex_af.Thm_GlobalTheory_SS_ArcInf_exists_lift
import Theorems.hex_67.hex_44.Thm_GlobalTheory_SS_Dil_exists_lift
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_c4.hex_a8.Thm_GlobalTheory_SS_OrdProd_exists_lift
import Theorems.hex_c9.hex_04.Thm_GlobalTheory_SS_PowLocus_exists_lift
import Theorems.hex_fb.hex_dc.Thm_GlobalTheory_SS_Smoothening_exists_lift
import Theorems.hex_bd.hex_91.Thm_GlobalTheory_SS_Weight_exists_lift
import Theorems.hex_35.hex_f7.Thm_GlobalTheory_SW_Lev_exists_lift
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_2c.hex_76.Thm_GlobalTheory_SecLiftClosed_exists_lift
import Theorems.hex_4f.hex_b2.Thm_GlobalTheory_SecLift_exists_lift
import Theorems.hex_cc.hex_f8.Thm_GlobalTheory_SecLimit_exists_lift
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_f9.hex_55.Thm_GlobalTheory_SemiAbelianDescent_exists_lift
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_95.Thm_GlobalTheory_SerreLemma_exists_lift
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_b3.hex_10.Thm_GlobalTheory_ShFam_Descent_BM_evR
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_0f.hex_92.Thm_GlobalTheory_ShFam_OpenReg_exists_lift
import Theorems.hex_63.hex_c0.Thm_GlobalTheory_SharpPull_exists_lift
import Theorems.hex_d4.hex_cd.Thm_GlobalTheory_SheafLES_map_apply
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_8f.hex_32.Thm_GlobalTheory_SpecialTorsion_exists_lift
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_b3.hex_95.Thm_GlobalTheory_Specialise_exists_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_38.hex_3a.Thm_GlobalTheory_TUniq_exists_lift
import Theorems.hex_1d.hex_41.Thm_GlobalTheory_TameResidue_exists_lift
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_4e.hex_86.Thm_GlobalTheory_ThetaDictCompare_exists_lift
import Theorems.hex_bc.hex_9d.Thm_GlobalTheory_TorsionGenus_exists_lift
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_08.hex_be.Thm_GlobalTheory_TorsionTranslate_exists_lift
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_TorusExt_exists_lift
import Theorems.hex_ea.hex_02.Thm_GlobalTheory_TorusLift_exists_lift
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_TorusQuotientLift_Graded_exists_lift
import Theorems.hex_a7.hex_93.Thm_GlobalTheory_TripleGlue_exists_lift
import Theorems.hex_ee.hex_66.Thm_GlobalTheory_TrivFlag_NormsAt_congr
import Theorems.hex_ff.hex_71.Thm_GlobalTheory_TrueGeo_ResReg_regAt
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_81.hex_8e.Thm_GlobalTheory_TwoLattices_exists_lift
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_79.hex_61.Thm_GlobalTheory_UU_BiLift_exists_lift
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_UU_TQ_exists_lift
import Theorems.hex_cd.hex_20.Thm_GlobalTheory_UU_TowerEx_exists_lift
import Theorems.hex_d5.hex_2c.Thm_GlobalTheory_UU_UnitCob_ev_eq_zero
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_de.hex_fd.Thm_GlobalTheory_Unif_PolyStep_exists_lift
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_22.hex_2b.Thm_GlobalTheory_VolBasic_Eff_nsmul
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_88.hex_b1.Thm_GlobalTheory_ZH_ClosLift_exists_lift
import Theorems.hex_0b.hex_10.Thm_GlobalTheory_ZH_ClosureLifting_exists_lift
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_2e.hex_af.Thm_GlobalTheory_ZH_SecCoord_exists_lift
import Theorems.hex_86.hex_80.Thm_GlobalTheory_ZH_TorsionValue_exists_lift
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_74.hex_6a.Thm_GlobalTheory_ZJ_TestNorm_exists_lift
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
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
import Theorems.hex_a0.hex_2b.Thm_PI_PrimeLogOverPWork_u3
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_bd.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_nsmul
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_96.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_dd.hex_01.Thm_ReciprocityTheory_PGsh_Up_u1
import Theorems.hex_7c.hex_66.Thm_ReciprocityTheory_PGsh_Up_u3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameGlue
open GlobalTheory.Cartier GlobalTheory.FrameGlue.PullEv
namespace GlobalTheory.FrameGlue
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsIntegral X] (p : ℕ) (ι : Type) (N : ℕ) (U : ι → X.Opens)
    (M : ι → Matrix (Fin N) (Fin N) X.functionField) (c : ι → Fin N → X.functionFieldˣ), GlobalTheory.FrameGlue.ModPFrames p U M c →
    ∀ (L : Fin N → LB X) (hL : ∀ i, (L i).IsLB) (m : ℕ), (∀ i, GlobalTheory.FrameGlue.PowOfFrames p U (fun a => c a i) m (L i)) →
    ∀ (Z : Scheme.{0}) [IsIntegral Z] (ι' : Z ⟶ X), (p : Γ(Z, ⊤)) = 0 →
      ∃ g : Fin N → Pic Z, FlagOfTriv g ∧ ∀ i, CechPic.pull ι' (cls (L i) (hL i)) = m • g i := by
  intro X _ p ι N U M c hF L hL m hPow Z _ ι' hp
  obtain ⟨h1, h2, h3⟩ := hF
  have hov := not_isUnit_of_eq_zero (X := X) ι' p hp
  obtain ⟨a₀, ha₀⟩ := h1 _ (hov (genericPoint Z))
  choose b₀ hb₀ using fun z : Z => h1 _ (hov z)
  have gen : ∀ {z : Z} {V : X.Opens}, ι' z ∈ V → ι' (genericPoint Z) ∈ V := fun {z V} h =>
    gen_mem (show z ∈ ι' ⁻¹ᵁ V from h)

  let r : Fin N → ι → Z.functionFieldˣ := fun i b => evu ι' (c b i / c a₀ i)
  have hr : ∀ i z b b', ι' z ∈ U b → ι' z ∈ U b' → UnitAt z ((r i b : Z.functionField) / r i b') := by
    intro i z b b' hb hb'
    have u1 := (h3 b a₀ _ (gen hb) ha₀ (hov _) i).1
    have u2 := (h3 b' a₀ _ (gen hb') ha₀ (hov _) i).1
    have u3 := (h3 b b' _ hb hb' (hov z) i).1
    have e : c b i / c a₀ i / (c b' i / c a₀ i) = c b i / c b' i := div_div_div_cancel_right _ _ _
    rw [← Units.val_div_eq_div_val, ← evu_div ι' u1 u2, e]
    exact unitAt_evu ι' u3
  let D : Fin N → CartierDiv Z := fun i => divOfCharts ι' U b₀ hb₀ (r i) (hr i)
  have hD : ∀ i z b, ι' z ∈ U b → (D i).IsEqn z (r i b) := fun i z b hb =>
    isEqn_divOfCharts ι' U b₀ hb₀ (r i) (hr i) hb
  refine ⟨fun i => toPic (D i), ?_, fun i => ?_⟩
  · refine ⟨fun i => toLB (D i), fun i => isLB_toLB _, fun i j => j.1.2, (M a₀).map (ev ι'), fun i => rfl,
      fun i => (presents_toLB _).isRatSec, fun z => ?_⟩
    have hb := hb₀ z
    have hxb := gen hb
    obtain ⟨Ma, hMa, hMaev⟩ := exists_lift ι' (h2 a₀ _ ha₀ (hov _)).1
    obtain ⟨Mb, hMb, hMbev⟩ := exists_lift ι' (h2 (b₀ z) _ hxb (hov _)).1
    have hdet : IsUnit Ma.det := by
      obtain ⟨d, hd, e⟩ := (h2 a₀ _ ha₀ (hov _)).2
      rw [← hMa, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at e
      rwa [IsFractionRing.injective _ X.functionField e] at hd
    have hinv : (M a₀)⁻¹ = Ma⁻¹.map (algebraMap _ X.functionField) := by
      rw [← hMa]
      refine Matrix.inv_eq_left_inv ?_
      rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.map_one _ (map_zero _) (map_one _)]
    have hP : (M a₀)⁻¹ * M (b₀ z) = (Ma⁻¹ * Mb).map (algebraMap _ X.functionField) := by
      rw [hinv, ← hMb, ← Matrix.map_mul]
    have hQ : ∀ i k, ev ι' (((M a₀)⁻¹ * M (b₀ z)) i k) = evR ι' ((Ma⁻¹ * Mb) i k) := by
      intro i k; rw [hP, Matrix.map_apply, ev_algebraMap]
    have hAB : (M a₀).map (ev ι') * (Ma⁻¹ * Mb).map (evR ι') = Mb.map (evR ι') := by
      rw [hMaev, ← Matrix.map_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    refine ⟨(Ma⁻¹ * Mb).map (evR ι'), fun i k hki => ?_, fun i k => ?_, ?_, fun i j hz => ?_⟩
    · rw [Matrix.map_apply, ← hQ]
      exact ev_eq_zero ι' ((h3 a₀ (b₀ z) _ ha₀ hxb (hov _) i).2.1 k hki)
    · rw [hAB, ← hMbev, Matrix.map_apply]
      exact regAt_ev ι' ((h2 (b₀ z) _ hb (hov z)).1 i k)
    · rw [hAB, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← ev_algebraMap, RingHom.map_det,
        RingHom.mapMatrix_apply, hMb]
      exact unitAt_ev ι' (h2 (b₀ z) _ hb (hov z)).2
    · have u := (h3 a₀ (b₀ z) _ ha₀ hxb (hov _) i).1
      have u' := (h3 (b₀ z) a₀ _ hxb ha₀ (hov _) i).1
      have reg1 : RegAt (ι' (genericPoint Z)) (((M a₀)⁻¹ * M (b₀ z)) i i) := by
        rw [hP]; exact ⟨_, rfl⟩
      have hii : evR ι' ((Ma⁻¹ * Mb) i i) = ev ι' ((c a₀ i / c (b₀ z) i : X.functionFieldˣ) : X.functionField) := by
        rw [← hQ]
        have := ev_eq_zero ι' (h3 a₀ (b₀ z) _ ha₀ hxb (hov _) i).2.2
        rwa [ev_sub ι' reg1 u.regAt, sub_eq_zero] at this
      have e1 := (hD i z (b₀ z) hb).iff_unitAt.1 (j.2.2 z hz)
      show UnitAt z ((Ma⁻¹ * Mb).map (evR ι') i i * (j.1.2 : Z.functionField))
      rw [Matrix.map_apply, hii, ← val_evu ι' u, show c a₀ i / c (b₀ z) i = (c (b₀ z) i / c a₀ i)⁻¹ from
        (inv_div _ _).symm, evu_inv ι' u', Units.val_inv_eq_inv_val, inv_mul_eq_div]
      exact e1
  · obtain ⟨s, hs, hsu⟩ := hPow i
    let t : ((L i).pull ι').ι → Z.functionFieldˣ := fun J => evu ι' (s (J PUnit.unit) / c a₀ i ^ m)
    have pres : Presents (m • D i) ((L i).pull ι') t := by
      refine ⟨pull_isLB (hL i) ι', fun J J' h => ?_, fun J z hz => ?_⟩
      · have hk : ι' (genericPoint Z) ∈ (L i).U (J PUnit.unit) := mem_pull.1 h.1
        have hk' : ι' (genericPoint Z) ∈ (L i).U (J' PUnit.unit) := mem_pull.1 h.2
        have hgX : genericPoint X ∈ (L i).U (J PUnit.unit) ⊓ (L i).U (J' PUnit.unit) := gen_mem ⟨hk, hk'⟩
        have e := hs (J PUnit.unit) (J' PUnit.unit) hgX
        have uk := hsu a₀ (J PUnit.unit) _ ha₀ hk (hov _)
        have uk' := hsu a₀ (J' PUnit.unit) _ ha₀ hk' (hov _)
        have hZ : genericPoint Z ∈ ι' ⁻¹ᵁ ((L i).U (J PUnit.unit) ⊓ (L i).U (J' PUnit.unit)) := ⟨hk, hk'⟩
        have hg : fnOf _ h ((((L i).pull ι').g J J' : Γ(Z, _)ˣ) : Γ(Z, _)) =
            ev ι' (fnOf _ hgX (((L i).g (J PUnit.unit) (J' PUnit.unit) : Γ(X, _)ˣ) : Γ(X, _))) := by
          rw [ev_fnOf ι' hgX _ hZ]
          show fnOf _ h (Units.val (∏ _k : PUnit, (res _ (pullU ι' _ ((L i).g (J PUnit.unit) (J' PUnit.unit)))) ^ (1 : ℤ))) = _
          rw [Fintype.prod_unique, zpow_one]
          exact fnOf_resG (X := Z) _ h _
        rw [hg, val_evu ι' uk, val_evu ι' uk', ← ev_mul ι' (regAt_fnOf (U := (L i).U (J PUnit.unit) ⊓ (L i).U (J' PUnit.unit))
          (show ι' (genericPoint Z) ∈ _ from ⟨hk, hk'⟩) hgX _) uk'.regAt]
        congr 1
        rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, e, mul_div_assoc]
      · have hk : ι' z ∈ (L i).U (J PUnit.unit) := mem_pull.1 hz
        have hb := hb₀ z
        refine ((hD i z (b₀ z) hb).nsmul m).iff_unitAt.2 ?_
        have u1 := hsu a₀ (J PUnit.unit) _ ha₀ (gen hk) (hov _)
        have u2 := (h3 (b₀ z) a₀ _ (gen hb) ha₀ (hov _) i).1
        have e : s (J PUnit.unit) / c a₀ i ^ m / (c (b₀ z) i / c a₀ i) ^ m = s (J PUnit.unit) / c (b₀ z) i ^ m := by
          rw [div_pow, div_div_div_cancel_right]
        show UnitAt z ((evu ι' (s (J PUnit.unit) / c a₀ i ^ m) : Z.functionField) / (evu ι' (c (b₀ z) i / c a₀ i) ^ m : Z.functionFieldˣ))
        rw [← evu_pow ι' u2, ← Units.val_div_eq_div_val, ← evu_div ι' u1 (unitAt_units_pow u2 m), e]
        exact unitAt_evu ι' (hsu (b₀ z) (J PUnit.unit) _ hb hk (hov z))
    rw [← map_nsmul, pres.toPic_eq]
    exact (cls_pull (hL i) ι' _).symm
end GlobalTheory.FrameGlue
