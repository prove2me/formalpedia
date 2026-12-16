-- Prove2me | solution 1 for GlobalTheory.HeckePointIdent.exists_frBor_of_dictLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:31:54.114401+00:00
-- url     : https://prove2.me/submissions/15e73b8f-f299-45e1-a8e4-ba26832e54e0

import Mathlib
import Definitions.hex_bf.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetOfSelfDual
import Definitions.hex_81.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKerLatticeBounds
import Definitions.hex_aa.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSimilitudeTriangularPeriodsOfHeckePoint
import Definitions.hex_e9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceOverTypePrimeDividesOrConjugate
import Definitions.hex_39.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceIdempotentUnderEqOfLiesOver
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_0d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReductionTrivialOfConjugatePlaceSelfDual
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_e1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvariance
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_72.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyTransferEquiv
import Definitions.hex_66.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfDepthValuations
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnramifiedCharacter
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetFrBorOfLift
import Theorems.hex_9a.hex_b4.Thm_GlobalTheory_HeckePointIdent_frBor_one_of_eq
import Theorems.hex_97.hex_0f.Thm_GlobalTheory_HeckePointIdent_exists_lift_all
import Theorems.hex_bf.hex_ab.Thm_GlobalTheory_HeckePointIdent_point_deriv_eq
import Theorems.hex_b5.hex_a6.Thm_GlobalTheory_HeckePointIdent_exists_quot_lattice
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3e.hex_0c.Thm_GlobalTheory_AutFunCompare_isInfEmb_unique
import Theorems.hex_e6.hex_5c.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_comp
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_34.hex_ab.Thm_GlobalTheory_Cartier_IsRegularFn_of_dvd
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_6e.hex_e9.Thm_GlobalTheory_GenericFreeness_HasBasisAway_of_dvd
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_d2.hex_2b.Thm_GlobalTheory_HasRationalTorsion_of_dvd
import Theorems.hex_5f.hex_72.Thm_GlobalTheory_HeckeCompare_IsAct_of_dvd
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_d0.hex_b4.Thm_GlobalTheory_HeckeParts_LocRep_mult
import Theorems.hex_25.hex_a4.Thm_GlobalTheory_HeckeTate_IsPart_of_dvd
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_9e.hex_1a.Thm_GlobalTheory_HkClopen_Loc_ex
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_c5.hex_be.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeckePrimeDetection_isHeckePrime_iff
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_64.hex_59.Thm_GlobalTheory_KS_InvHom_inv_mul
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_b7.hex_49.Thm_GlobalTheory_KeyRoot_IsValAt_ne_zero
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_7d.hex_87.Thm_GlobalTheory_LettersCheck_isInfEmb_unique
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_a3.hex_db.Thm_GlobalTheory_MarkCoset_finVec_div
import Theorems.hex_58.hex_ee.Thm_GlobalTheory_MarkCoset_latG_spec
import Theorems.hex_5b.hex_b4.Thm_GlobalTheory_MarkCoset_rational_matrix
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_9b.hex_21.Thm_GlobalTheory_Member_LatMove_fin_mul
import Theorems.hex_41.hex_00.Thm_GlobalTheory_Member_LatMove_fin_one
import Theorems.hex_6d.hex_dc.Thm_GlobalTheory_Member_LatMove_mem_lat_iff
import Theorems.hex_12.hex_ec.Thm_GlobalTheory_Member_LatMove_move_iff
import Theorems.hex_65.hex_02.Thm_GlobalTheory_Member_LatMove_move_mem
import Theorems.hex_84.hex_45.Thm_GlobalTheory_Member_infiniteAdele_bijective
import Theorems.hex_c2.hex_35.Thm_GlobalTheory_Member_latG_selfDual
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_23.hex_ce.Thm_GlobalTheory_Relab_relab_good
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_5a.hex_c2.Thm_GlobalTheory_RigidGeneric_fin_one
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d8.hex_fd.Thm_GlobalTheory_SelectIdem_LocDvd_of_dvd
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_28.hex_c6.Thm_GlobalTheory_SimLift_IsSimMod_of_dvd
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_39.hex_86.Thm_GlobalTheory_T_archimedeanMatrix_unitary_continuous_multiplicative
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_d4.hex_de.Thm_GlobalTheory_TwistTie_perFr_of_unitary
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_Sym_of_dvd
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_3b.hex_8b.Thm_UpperTheory_Reformulated_B_Qh26_isInfEmb_unique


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
open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
  ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open Formalism.IndefR.FWT (castDict)
open scoped TensorProduct Matrix MonObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.HeckeEx.fieldCAt GlobalTheory.HeckeEx.algClosedCAt
open GlobalTheory GlobalTheory.HeckePointIdent
set_option maxHeartbeats 1600000
namespace GlobalTheory.HeckePointIdent
theorem _root_.solution {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {V W : HSp D} (hV : V = W)
    {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l}
    {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ} (hr : V.rank = r) {U : Unf Xo c σ r}
    {dict : GA D V → Σ k, Frame (U.X k).Ψ r} (io : Dw.La →ₗ[𝓞 D.host.E] (Fin r → D.host.E)) {g : ℕ}
    {e : Fin g ≃ Σ τ : D.host.E →+* ℂ, Fin (Dw.mult τ)}
    {F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => relab c σ (e j).1)}
    {ik : U.Comp → Fin F.n} {φ : ∀ k, (F.Di (ik k)).La ≃ₗ[𝓞 D.host.E] (U.X k).Λ}
    {th : ∀ k, (U.X k).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
    {x₀ : (D.host.E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ}
    (hσ : GoodEmb c σ) (hU : IsUnf U) (hpq : 1 ≤ Dw.p + Dw.q) (hA : l.A = 1) (hW : ∀ k, ModelW V hr (U.X k))
    (hio : LatEmb V (LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ io))
    (hL : DictLat U V hr dict (LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ io) e F ik φ th x₀)
    (hth : ∀ k τ, Formalism.MainNotions.StandardLattice.IsInfEmb τ.1 (th k τ)) (hdom : ∀ h, (dict h).2 ∈ (U.X (dict h).1).dom)
    {𝔓 : Ideal (𝓞 D.host.E)} {p k : ℕ} (hp : GlobalTheory.IndefiniteRowSideFullHecke.HeckePrimeDetection.IsHeckePrime l 𝔓 p) (Rc : Finset (GA D W))
    (hcos : ∀ (g : GA D W) (L' : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)),
      𝔓 • latG W g ≤ L' → 𝔓.map (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) • L' ≤ latG W g →
      (∀ v : Fin W.rank → D.host.E, (∀ y ∈ L', ∃ n : ℤ,
        Algebra.trace ℚ D.host.E (-(-D.host.xi0) * herm (-W.gram.transpose) v y) = n) ↔ v ∈ L') →
      (L' ⊓ latG W g).toAddSubgroup.relIndex (latG W g).toAddSubgroup = Ideal.absNorm 𝔓 ^ k →
      ∃ a ∈ Rc, latG W (g * a) = L' ∧ a ∈ GfC W ∧ ∀ p' : ℕ, p * p' ≡ 1 [MOD l.M] →
        ∀ y x w : Fin W.rank → Af D.host.F ⊗[D.host.F] D.host.E, y ∈ latGHat W 1 →
          (∃ x₁ ∈ latGHat W g, x - (finHom W g).1 *ᵥ y = l.M • x₁) →
          (∃ w₁ ∈ latGHat W (g * a), w - (finHom W (g * a)).1 *ᵥ y = l.M • w₁) →
          ∃ s ∈ latGHat W (g * a), w - (p * p') • x = l.M • s)
    (h : GA D W) (hx : (castDict hV dict h).2 ∈ (U.X (castDict hV dict h).1).dom)
    (C : Subgroup (Over.mk (U.un (castDict hV dict h).1 ⟨(castDict hV dict h).2, hx⟩).x ⟶ Xo.univ.t.G))
    (hK : Xo.univ.t.HeckeKer (Over.mk (U.un (castDict hV dict h).1 ⟨(castDict hV dict h).2, hx⟩).x) Dw 𝔓 p k C)
    (z : FrPt Xo c (CAt σ))
    (ψ : pullback Xo.univ.t.G.hom (U.un (castDict hV dict h).1 ⟨(castDict hV dict h).2, hx⟩).x ⟶
      pullback Xo.univ.t.G.hom z.x)
    (ψp : (Over.mk (U.un (castDict hV dict h).1 ⟨(castDict hV dict h).2, hx⟩).x ⟶ Xo.univ.t.G) →*
      (Over.mk z.x ⟶ Xo.univ.t.G))
    (hI : IsHkIsog p (U.un (castDict hV dict h).1 ⟨(castDict hV dict h).2, hx⟩).x z.x C ψ ψp)
    (hLie : ∀ τ j, IsLieImageH p ψ ((U.un (castDict hV dict h).1 ⟨(castDict hV dict h).2, hx⟩).u τ j) (z.u τ j)) :
    ∃ a ∈ Rc, ∃ (hx' : (castDict hV dict (h * a)).2 ∈ (U.X (castDict hV dict (h * a)).1).dom) (t : Ix Dw → (CAt σ)ˣ),
      (∀ j, j ≠ none → t j = 1) ∧
        FrBor t (U.un (castDict hV dict (h * a)).1 ⟨(castDict hV dict (h * a)).2, hx'⟩) z := by
  subst hV
  subst hr
  change DictLat U V rfl dict io e F ik φ th x₀ at hL
  change LatEmb V io at hio
  change ∃ a ∈ Rc, ∃ (hx' : (dict (h * a)).2 ∈ (U.X (dict (h * a)).1).dom) (t : Ix Dw → (CAt σ)ˣ),
      (∀ j, j ≠ none → t j = 1) ∧ FrBor t (U.un (dict (h * a)).1 ⟨(dict (h * a)).2, hx'⟩) z
  have hG : ∀ k, (U.X k).Gm = -V.gramᵀ := fun k => (hW k).1
  have hξ : ∀ k, (U.X k).ξ0 = -D.host.xi0 := fun k => (hW k).2
  have hEF : ∀ k a b, (((F.Di (ik k)).EF a b : ℤ) : ℚ) = Algebra.trace ℚ D.host.E
      (-(-D.host.xi0) * herm (-V.gramᵀ) (φ k a : Fin V.rank → D.host.E) (φ k b)) := fun k a b => by
    rw [hL.1.1, hG, hξ]
  have hty := (GlobalTheory.Relab.relab_good _ H l c σ hσ).2.2.2 Dw g e
  obtain ⟨θa, hθa⟩ := (GlobalTheory.Member.infiniteAdele_bijective D).1
  obtain ⟨hAr, -, -⟩ := GlobalTheory.T.archimedeanMatrix_unitary_continuous_multiplicative D V θa hθa
  have hp0 : p ≠ 0 := hp.2.2.2.1.ne_zero
  have hM0 : l.M ≠ 0 := by have := l.three_le; omega
  obtain ⟨p', hp'⟩ : ∃ p', p * p' ≡ 1 [MOD l.M'] := by
    have hc : p.Coprime l.M' :=
      (Nat.Prime.coprime_iff_not_dvd hp.2.2.2.1).2 (GlobalTheory.IndefiniteRowSideFullHecke.HeckePrimeDetection.isHeckePrime_iff.1 hp).2.2.2.2
    have h0 : 0 < l.M'.totient := Nat.totient_pos.2 (Nat.lcm_pos (Nat.pos_of_ne_zero hM0) l.A_pos)
    refine ⟨p ^ (l.M'.totient - 1), ?_⟩
    rw [← pow_succ', Nat.sub_add_cancel h0]
    exact Nat.ModEq.pow_totient hc

  obtain ⟨P, hPe, hP, hy, hd⟩ := hL.1.2 (dict h).1 ⟨(dict h).2, hx⟩
  obtain ⟨j, P', hP', hz⟩ := F.onto z.x z.x_over
  obtain ⟨gam, θ, hl, hθ, hθE, hθP, ⟨b1, b2, b3⟩, hmk, hder⟩ :=
    exists_lift_all F (ik (dict h).1) j P P' hP hP' hp hy hz.symm C ψ ψp hK hI
  obtain ⟨γ₁, hγ₁, hΛ₁, hm₁, hf₁⟩ := hL.2 h
  have hΛ₁' : (U.X (dict h).1).Λ = latG V (γ₁ * h) := SetLike.coe_injective (hΛ₁.trans (Set.image_id _))
  obtain ⟨jm, hjinj, hjθ, hjg, hjE, c1, c2, c3, c4⟩ := exists_quot_lattice (-V.gramᵀ) (-(-D.host.xi0)) _ _ _ (φ (dict h).1)
    (hEF _) (hΛ₁' ▸ (GlobalTheory.Member.latG_selfDual D V (γ₁ * h) _ rfl).2.2) hp0 gam θ hθ hθE _ _ _ b1 b2 b3
  rw [hΛ₁'] at c1 c2 c4

  obtain ⟨a, ha, hlat, haf, hkeep⟩ := hcos (γ₁ * h) _ c1 c2 c3 c4
  obtain ⟨γ₂, hγ₂, hΛ₂, hm₂, hf₂⟩ := hL.2 (h * a)
  have hΛ₂' : (U.X (dict (h * a)).1).Λ = latG V (γ₂ * (h * a)) := SetLike.coe_injective (hΛ₂.trans (Set.image_id _))
  have e₀ : γ₂ * (h * a) = γ₂ * γ₁⁻¹ * (γ₁ * h * a) := by group
  obtain ⟨δ, hδu, hδf, hδa⟩ := GlobalTheory.MarkCoset.rational_matrix V (γ₂ * γ₁⁻¹) (mul_mem hγ₂ (inv_mem hγ₁))
  have hri : ∀ v, δ.1 *ᵥ ((δ⁻¹).1 *ᵥ v) = v :=
    fun v => by rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hli : ∀ v, (δ⁻¹).1 *ᵥ (δ.1 *ᵥ v) = v :=
    fun v => by rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  have hmove : ∀ v, v ∈ LinearMap.range jm ↔ δ.1 *ᵥ v ∈ (U.X (dict (h * a)).1).Λ := fun v => by
    rw [← hlat, hΛ₂', e₀, GlobalTheory.Member.LatMove.mem_lat_iff, GlobalTheory.Member.LatMove.mem_lat_iff, ← hδf]
    exact GlobalTheory.Member.LatMove.move_iff V _ _ _
  let g₀ : (F.Di j).La →ₗ[𝓞 D.host.E] (U.X (dict (h * a)).1).Λ :=
    { toFun := fun b => ⟨δ.1 *ᵥ jm b, (hmove _).1 (LinearMap.mem_range_self jm b)⟩
      map_add' := fun u v => Subtype.ext (by
        show δ.1 *ᵥ jm (u + v) = δ.1 *ᵥ jm u + δ.1 *ᵥ jm v
        rw [map_add, Matrix.mulVec_add])
      map_smul' := fun s v => Subtype.ext (by
        show δ.1 *ᵥ jm (s • v) = s • δ.1 *ᵥ jm v
        rw [map_smul]
        exact Matrix.mulVec_smul δ.1 s _) }
  have hg₀ : Function.Bijective g₀ := by
    refine ⟨fun u v e => hjinj ?_, fun v => ?_⟩
    · have : δ.1 *ᵥ jm u = δ.1 *ᵥ jm v := congrArg Subtype.val e
      rw [← hli (jm u), this, hli]
    · obtain ⟨b, hb⟩ := (hmove ((δ⁻¹).1 *ᵥ v.1)).2 (by rw [hri]; exact v.2)
      exact ⟨b, Subtype.ext (by show δ.1 *ᵥ jm b = v.1; rw [hb, hri])⟩
  obtain ⟨gm, hgm⟩ : ∃ gm : (F.Di j).La ≃ₗ[𝓞 D.host.E] (F.Di (ik (dict (h * a)).1)).La,
      ∀ b, (φ _ (gm b) : Fin V.rank → D.host.E) = δ.1 *ᵥ jm b :=
    ⟨(LinearEquiv.ofBijective g₀ hg₀).trans (φ _).symm, fun b => by
      rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]; rfl⟩
  have hδn : ∀ (m : ℕ) v, δ.1 *ᵥ (m • v) = m • δ.1 *ᵥ v := fun m v => map_nsmul δ.1.mulVecLin.toAddMonoidHom m v
  obtain ⟨Pa, hPae, hPa, hya, hda⟩ := hL.1.2 (dict (h * a)).1 ⟨(dict (h * a)).2, hdom _⟩
  obtain ⟨k₁, k₂⟩ := point_deriv_eq F hpq hσ hty hA hP' hPa hp0 hl gm
    (fun u v => by
      have h1 := hEF _ (gm u) (gm v)
      rw [hgm, hgm, hδu, ← hjE] at h1
      exact_mod_cast h1)
    (fun v hv => by
      obtain ⟨x, hx⟩ := hmk p' hp' v hv
      have hy1 : finVec V (io v) ∈ latGHat V 1 :=
        ((GlobalTheory.MarkCoset.latG_spec D V 1).1 _).1 (hio.2 ▸ LinearMap.mem_range_self io v)
      obtain ⟨w₂, hw₂, ew₂⟩ := hm₂ v hv
      obtain ⟨s, hs, es⟩ := hkeep p' (hp'.of_dvd (Nat.dvd_lcm_left _ _)) (finVec V (io v))
        (finVec V (φ _ (F.t (ik (dict h).1) v) : Fin V.rank → D.host.E))
        (finVec V ((δ⁻¹).1 *ᵥ (φ _ (F.t (ik (dict (h * a)).1) v) : Fin V.rank → D.host.E))) hy1 (hm₁ v hv) (by
          have e₁ : γ₁ * h * a = (γ₂ * γ₁⁻¹)⁻¹ * (γ₂ * (h * a)) := by group
          refine ⟨(finHom V (γ₂ * γ₁⁻¹)⁻¹).1 *ᵥ w₂, e₁ ▸ GlobalTheory.Member.LatMove.move_mem V _ _ _ hw₂, ?_⟩
          have h2 := congrArg (fun u => (finHom V (γ₂ * γ₁⁻¹)⁻¹).1 *ᵥ u) ew₂
          have h3 : (finHom V (γ₂ * γ₁⁻¹)⁻¹).1 *ᵥ (l.M • w₂) = l.M • (finHom V (γ₂ * γ₁⁻¹)⁻¹).1 *ᵥ w₂ :=
            map_nsmul (finHom V (γ₂ * γ₁⁻¹)⁻¹).1.mulVecLin.toAddMonoidHom l.M w₂
          have h4 : ∀ u, (finHom V (γ₂ * γ₁⁻¹)⁻¹).1 *ᵥ finVec V u = finVec V ((δ⁻¹).1 *ᵥ u) := fun u => by
            conv_lhs => rw [← hri u, ← hδf, ← GlobalTheory.Member.LatMove.fin_mul, inv_mul_cancel, GlobalTheory.Member.LatMove.fin_one]
          rw [← h3, ← h4, e₁, GlobalTheory.Member.LatMove.fin_mul, ← Matrix.mulVec_sub]
          exact h2)
      obtain ⟨w, hw, e'⟩ := GlobalTheory.MarkCoset.finVec_div V l.M hM0
        ((δ⁻¹).1 *ᵥ (φ _ (F.t (ik (dict (h * a)).1) v) : Fin V.rank → D.host.E) -
          (p * p') • (φ _ (F.t (ik (dict h).1) v) : Fin V.rank → D.host.E)) s (by
          rw [← es]
          funext i
          exact (TensorProduct.tmul_sub _ _ _).trans (congrArg _ (map_nsmul (TensorProduct.mk D.host.F (Af D.host.F) D.host.E 1) (p * p') _)))
      obtain ⟨b, hb⟩ : w ∈ LinearMap.range jm := by
        rw [← hlat, GlobalTheory.Member.LatMove.mem_lat_iff, hw]
        exact hs
      refine ⟨gm (x - b), (φ _).injective (Subtype.ext ?_)⟩
      have h5 : (φ _ (F.t (ik (dict (h * a)).1) v) : Fin V.rank → D.host.E) =
          δ.1 *ᵥ ((p * p') • (φ _ (F.t (ik (dict h).1) v) : Fin V.rank → D.host.E) + l.M • jm b) := by
        rw [hb, ← sub_eq_iff_eq_add'.1 e', hri]
      rw [hgm, map_add, map_nsmul, Submodule.coe_add, Submodule.coe_smul_of_tower, hgm, h5, ← hδn, ← Matrix.mulVec_add,
        hx, map_add, hjg, map_nsmul, map_nsmul, map_nsmul, map_sub, Submodule.coe_smul_of_tower, smul_smul, smul_sub,
        add_add_sub_cancel])
    (fun b => by
      rw [← hθP, ← map_nsmul, ← map_nsmul]
      refine congrArg hl (funext fun n => ?_)
      rw [hPe, hPae, hgm, map_nsmul, hjθ]
      refine GlobalTheory.TwistTie.perFr_of_unitary _ _ (fun τ => ((hU.2.1 _).2 τ).trans ((hU.2.1 _).2 τ).symm)
        (by rw [hG, hG]) (by rw [(hU.2.1 _).1, (hU.2.1 _).1]) (by rw [hG]; exact hδu) (fun τ h₁ h₂ => ?_) _ _ _
      rw [hf₁ ⟨τ, h₁⟩, hf₂ ⟨τ, h₂⟩, GlobalTheory.LettersCheck.isInfEmb_unique τ _ _ (hth _ ⟨τ, h₁⟩) (hθa τ),
        GlobalTheory.LettersCheck.isInfEmb_unique τ _ _ (hth _ ⟨τ, h₂⟩) (hθa τ), e₀, (hAr τ).2.1, (hAr τ).2.1 (γ₁ * h) a,
        (hAr τ).2.2.1 a haf, hδa τ _ (hθa τ), Matrix.mul_one, ← Matrix.mul_assoc]
      rfl)
  refine ⟨a, ha, hdom _, frBor_one_of_eq _ _ (hz.symm.trans (k₁.trans hya.symm)) (funext fun τ => funext fun n => ?_)⟩
  obtain ⟨wv, hw1, hw2, hw3⟩ := hLie τ n
  have d2 := hder (Pi.single (e.symm ⟨τ, n⟩) 1) wv hw2 ((congrArg (IsDerivAt0 (fun z => (F.ex (ik (dict h).1) P z).left)
    (Pi.single (e.symm ⟨τ, n⟩) 1)) hw1).mpr (hd τ n))
  exact hw3.trans (k₂ _ _ _ d2 (hda τ n))
end GlobalTheory.HeckePointIdent
