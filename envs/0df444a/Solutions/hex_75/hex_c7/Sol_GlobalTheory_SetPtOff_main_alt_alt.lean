-- Prove2me | solution 1 for GlobalTheory.SetPtOff.main_alt_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:37:17.82671+00:00
-- url     : https://prove2.me/submissions/b897b855-0047-493c-9cd3-1c6917b4f417

import Definitions.hex_18.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetPointGood
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_9f.hex_7c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_BoundAtTwoThreeFamilyFon
import Definitions.hex_c8.hex_26.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NormChoiceFacts
import Definitions.hex_c8.hex_ae.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ImportsMoreExtraStatement
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_7f.hex_f0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HoldsAll
import Definitions.hex_1f.hex_16.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_GaloisConditionFourOf
import Definitions.hex_cc.hex_db.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_MainAltAltTer
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_DeRhamFamilyAway
import Definitions.hex_99.hex_56.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_GaloisConditionThreeOf
import Definitions.hex_db.hex_2d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ImportsFurtherAlt
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_18.hex_d0.Thm_Formalism_CyclotomicNorms_PermutationFixedPoints_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main
import Theorems.hex_6a.hex_36.Thm_Formalism_HC_HostRaw_artin
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_4a.hex_c5.Thm_Formalism_LIFT_CocyclePolynomialSubmodules_main
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5e.hex_5e.Thm_Formalism_MainNotions_N_admG4_of_goodR
import Theorems.hex_72.hex_5a.Thm_Formalism_MainNotions_N_continuous_family_of
import Theorems.hex_f0.hex_f0.Thm_Formalism_MainNotions_N_galois_condition_five_of
import Theorems.hex_04.hex_b7.Thm_Formalism_MainNotions_N_galois_condition_one_of_alt
import Theorems.hex_09.hex_67.Thm_Formalism_MainNotions_N_galois_condition_six_of
import Theorems.hex_57.hex_a4.Thm_Formalism_MainNotions_N_galois_condition_three_of_alt_alt
import Theorems.hex_d8.hex_bb.Thm_Formalism_MainNotions_N_semisimple_decomposition_of
import Theorems.hex_81.hex_8b.Thm_Formalism_MainNotions_N_semisimple_family_of
import Theorems.hex_a5.hex_03.Thm_GlobalTheory_AbelianSumIdentityFirst_main
import Theorems.hex_aa.hex_32.Thm_GlobalTheory_AdmJointAssembly_main
import Theorems.hex_b1.hex_fb.Thm_GlobalTheory_AdmReadBridge_main
import Theorems.hex_21.hex_5f.Thm_GlobalTheory_AdmissibleCore_main
import Theorems.hex_c9.hex_79.Thm_GlobalTheory_AlgCharFromGal_main
import Theorems.hex_72.hex_60.Thm_GlobalTheory_AmbBlockDecomp_main
import Theorems.hex_43.hex_f6.Thm_GlobalTheory_AmbWT_main
import Theorems.hex_a9.hex_9f.Thm_GlobalTheory_AmbientDual_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_23.hex_40.Thm_GlobalTheory_BCGalAll_main
import Theorems.hex_c1.hex_00.Thm_GlobalTheory_BCGal_main
import Theorems.hex_3d.hex_96.Thm_GlobalTheory_BlockDet_main
import Theorems.hex_0e.hex_85.Thm_GlobalTheory_BridgeAdmDict_main
import Theorems.hex_7b.hex_42.Thm_GlobalTheory_BridgeAdmDict_main_alt_alt
import Theorems.hex_d1.hex_6d.Thm_GlobalTheory_CharCancel_main
import Theorems.hex_ad.hex_ae.Thm_GlobalTheory_ChiOneNoPt_main
import Theorems.hex_5c.hex_e8.Thm_GlobalTheory_ConsEveryFamilyWild_main
import Theorems.hex_62.hex_f2.Thm_GlobalTheory_CrysChiOne_main
import Theorems.hex_a8.hex_3c.Thm_GlobalTheory_CrysChiOne_main_alt_alt
import Theorems.hex_b9.hex_af.Thm_GlobalTheory_CrysFromGTwo_main
import Theorems.hex_db.hex_e8.Thm_GlobalTheory_CrysFromGTwo_main_alt_alt
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_CycInertial_main
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_DeRhamSplit_main
import Theorems.hex_fb.hex_da.Thm_GlobalTheory_DecompForms_main
import Theorems.hex_ec.hex_3b.Thm_GlobalTheory_DepthZeroLoc_main
import Theorems.hex_cb.hex_d0.Thm_GlobalTheory_DepthZeroType_main
import Theorems.hex_31.hex_7f.Thm_GlobalTheory_DesignFromSize_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_2e.hex_1c.Thm_GlobalTheory_DualTwistCrys_main
import Theorems.hex_1a.hex_08.Thm_GlobalTheory_DualTwistCrys_main_alt_alt
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_3b.hex_5d.Thm_GlobalTheory_FontaineAdm_fontaineProperties_all_places
import Theorems.hex_dd.hex_3e.Thm_GlobalTheory_GLq_HcRing_main
import Theorems.hex_99.hex_cc.Thm_GlobalTheory_GLq_Leibniz_main
import Theorems.hex_bf.hex_20.Thm_GlobalTheory_GLq_ResCuspProd_main
import Theorems.hex_54.hex_4f.Thm_GlobalTheory_GTwoTheta_main
import Theorems.hex_82.hex_98.Thm_GlobalTheory_GTwoTheta_main_alt_alt
import Theorems.hex_77.hex_10.Thm_GlobalTheory_GalSum_main
import Theorems.hex_b5.hex_1c.Thm_GlobalTheory_HCComm_main
import Theorems.hex_a5.hex_96.Thm_GlobalTheory_HeckeComp_main
import Theorems.hex_e5.hex_fb.Thm_GlobalTheory_HostJumpSets_main
import Theorems.hex_fe.hex_8c.Thm_GlobalTheory_HubFon_main
import Theorems.hex_4e.hex_98.Thm_GlobalTheory_HubFon_main_alt_alt
import Theorems.hex_87.hex_83.Thm_GlobalTheory_HubX_Assembly_main
import Theorems.hex_97.hex_cf.Thm_GlobalTheory_HubX_Assembly_main_alt_alt
import Theorems.hex_5c.hex_c6.Thm_GlobalTheory_HubX_SplitDecl_main
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_e5.hex_81.Thm_GlobalTheory_InertiaLift_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_e1.hex_a2.Thm_GlobalTheory_InvariantBotOrTop_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_ce.hex_40.Thm_GlobalTheory_JumpDictRec_main
import Theorems.hex_f5.hex_a2.Thm_GlobalTheory_JumpStatement_holds_all_alt
import Theorems.hex_c9.hex_d1.Thm_GlobalTheory_LabelNorm_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_4e.hex_e8.Thm_GlobalTheory_LenUnitPow_main
import Theorems.hex_af.hex_c8.Thm_GlobalTheory_LocCompSplit_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_18.hex_aa.Thm_GlobalTheory_MatrixEntryBound_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_7a.hex_41.Thm_GlobalTheory_MuTameQS_main
import Theorems.hex_e9.hex_38.Thm_GlobalTheory_NFacts_CoreNormFacts_admA
import Theorems.hex_00.hex_3a.Thm_GlobalTheory_NFacts_Core_admA
import Theorems.hex_a5.hex_3a.Thm_GlobalTheory_NRows_Inputs_Conclusion1
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_15.hex_5a.Thm_GlobalTheory_NRows_LinkedInputs_Conclusion1
import Theorems.hex_e8.hex_7f.Thm_GlobalTheory_NRows_Parts_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_e3.hex_c1.Thm_GlobalTheory_NatMulMem_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_cc.hex_89.Thm_GlobalTheory_NormSumLt_main
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_e5.hex_0f.Thm_GlobalTheory_OrthogonalDesignFromSize_main
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_PadicComplexHost_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_d6.hex_92.Thm_GlobalTheory_Per_AmbFil_main
import Theorems.hex_a3.hex_84.Thm_GlobalTheory_PointConditions_main
import Theorems.hex_71.hex_6b.Thm_GlobalTheory_PointRepAboveL_main
import Theorems.hex_cd.hex_fd.Thm_GlobalTheory_PointRepConj_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_23.hex_0a.Thm_GlobalTheory_PolynomialNormBound_main
import Theorems.hex_99.hex_ed.Thm_GlobalTheory_PowerImageOpen_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_ProductLeftMaps_main
import Theorems.hex_f1.hex_b5.Thm_GlobalTheory_ProofStatement_main
import Theorems.hex_04.hex_86.Thm_GlobalTheory_Proof_BlockDeterminant_main
import Theorems.hex_78.hex_38.Thm_GlobalTheory_Proof_LocalGlobalAssembly_main
import Theorems.hex_6a.hex_a2.Thm_GlobalTheory_Proof_pointObjects_transport_along_conjugation_over_fraction_field_main
import Theorems.hex_db.hex_eb.Thm_GlobalTheory_Pst_NoLogTheta_main
import Theorems.hex_fe.hex_26.Thm_GlobalTheory_Published_cheb_holds
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_47.hex_76.Thm_GlobalTheory_RepConjUniq_main
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_e2.hex_04.Thm_GlobalTheory_SetPtOff_litBurnside_all
import Theorems.hex_27.hex_6f.Thm_GlobalTheory_SetPtOff_main
import Theorems.hex_02.hex_bb.Thm_GlobalTheory_SimilarTranspose_main
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_0f.hex_06.Thm_GlobalTheory_SpanLoc_main
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_d1.hex_bf.Thm_GlobalTheory_SphLoc_main
import Theorems.hex_3d.hex_ff.Thm_GlobalTheory_SplitAdelic_main
import Theorems.hex_60.hex_45.Thm_GlobalTheory_SplitDecl_main
import Theorems.hex_71.hex_9b.Thm_GlobalTheory_SplittingAlgebra_main
import Theorems.hex_62.hex_cc.Thm_GlobalTheory_SublatticeFacts_main
import Theorems.hex_56.hex_1f.Thm_GlobalTheory_SubrepTopBot_main
import Theorems.hex_05.hex_e7.Thm_GlobalTheory_SummandJumps_main
import Theorems.hex_77.hex_e8.Thm_GlobalTheory_T_blochKato_localCondition_all_localizations
import Theorems.hex_8e.hex_54.Thm_GlobalTheory_T_completion_comparison_admissible_every_place_over
import Theorems.hex_fe.hex_ad.Thm_GlobalTheory_T_integral_tate_H2_top
import Theorems.hex_a1.hex_b6.Thm_GlobalTheory_T_split_bound_of_params_alt
import Theorems.hex_c1.hex_1e.Thm_GlobalTheory_T_unramifiedClassFieldBound_of_artin
import Theorems.hex_c1.hex_45.Thm_GlobalTheory_TameDesign_main
import Theorems.hex_99.hex_c6.Thm_GlobalTheory_TameFixedLift_main
import Theorems.hex_b7.hex_20.Thm_GlobalTheory_TypeBlockConj_main
import Theorems.hex_78.hex_fc.Thm_GlobalTheory_TypeBlockPf_main
import Theorems.hex_e6.hex_96.Thm_GlobalTheory_TypeUeHalf_main
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_UltrametricPowerBound_main
import Theorems.hex_b1.hex_96.Thm_GlobalTheory_UnRep_StdInhab_main
import Theorems.hex_e7.hex_cf.Thm_GlobalTheory_UnimodularLatticeLemma_main
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main
import Theorems.hex_f0.hex_c7.Thm_GlobalTheory_VectorInclusion_main
import Theorems.hex_93.hex_a2.Thm_GlobalTheory_WildAdditive_main
import Theorems.hex_e1.hex_5c.Thm_GlobalTheory_WildChar_main
import Theorems.hex_fd.hex_99.Thm_GlobalTheory_WildCycGen_main
import Theorems.hex_7e.hex_d8.Thm_GlobalTheory_WildSetSQ_main
import Theorems.hex_92.hex_71.Thm_GlobalTheory_WildUnipotent_main
import Theorems.hex_7c.hex_22.Thm_GlobalTheory_admissible_shape_and_epsilon_at_every_localisation_main
import Theorems.hex_c1.hex_98.Thm_GlobalTheory_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_4a.hex_7d.Thm_PI_HJP_main
import Theorems.hex_41.hex_5e.Thm_PI_IntAdCpctOpenWork_main
import Theorems.hex_8a.hex_6c.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_QRG_main
import Theorems.hex_42.hex_9a.Thm_PI_UnitaryGroupMassFormula_HassePresH_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_cc.hex_74.Thm_UpperTheory_GalS_Parts_main
import Theorems.hex_31.hex_0d.Thm_UpperTheory_GalS_g3
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open GlobalTheory GlobalTheory.SetPtOff
namespace GlobalTheory.SetPtOff
theorem _root_.solution : Hypotheses₂ → ∀ (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (nch : NChoice D) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (X : KillingConditions.HubData D) (C₂ : ℝ), _root_.GlobalTheory.NLink.SetupAlt L nch HW X C₂ → ∀ i, D.nd.l i ∉ TwistedPlaces.gset D → ∀ π ∈ D.nd.Zgood i, SetPt i (X.r i) (X.ρ i) π := by
  intro hP D L P nch HW F Cm X C₂ hS i hi π hπ
  have fa := hS.facts
  have hHub := _root_.GlobalTheory.T.split_bound_of_params_alt hP.font hP.fin GlobalTheory.Published.cheb_holds D L HW F (rowC C₂) nch X 120 0 hS.canon P
    (by linarith [hS.big]) le_rfl (by exact_mod_cast (Real.exp_pos _).le) (fa.admJ L hS.par) hS.par67 fa.admA
    fa.Conclusion1.1 fa.Conclusion1.2.2 fa.Conclusion2.1 fa.Conclusion2.2.2 fa.rhoBar fa.large.2.1 fa.large.2.2 fa.nct fa.trip fa.same fa.block
    fa.muUnr fa.depthG
  have hR : RestPt i (X.r i) (X.ρ i) π := hHub.2.2.2.2.2.2.2.1 i hi π hπ
  have hHG : HG D.nd D.naut i := ⟨π, (D.Zgood_tie i π).1 hπ⟩
  have hZ : π ∈ D.nd.Z i := (D.Z_tie i π).2 ((D.Zgood_tie i π).1 hπ).1
  have hJ := _root_.GlobalTheory.JumpStatement.holds_all_alt D L (fa.admJ L hS.par)
  have hdec : TruncatedSeriesCountingIdentities.SemisimpleDecomposition (D := D) i (X.r i) (X.ρ i) π :=
    semisimple_decomposition_of D i (X.r i) (X.ρ i) π fa.admA.2.2.2.2.2.2 hR.good hR.rho hR.ss
  exact ⟨_root_.Formalism.MainNotions.N.galois_condition_one_of_alt D i (X.r i) fa.Conclusion1.1 hR.good,
    _root_.GlobalTheory.GTwoTheta.main_alt_alt hP.font D L fa.g2.1 hJ.1 hJ.2.2.1 i (X.r i) (X.ρ i) π hR.good hR.ng0 hR.ng1 hZ hdec,
    _root_.Formalism.MainNotions.N.galois_condition_three_of_alt_alt D i (X.r i) (X.ρ i) π fa.Conclusion1.1 hR.good hdec hR.cont hHG fa.rhoBar (litBurnside_all D) hR.g3,
    _root_.Formalism.MainNotions.N.admG4_of_goodR D i (X.r i) fa.Conclusion1.1 hR.good,
    galois_condition_five_of D i (X.r i) fa.Conclusion2.1 hHG hR.good,
    (GlobalTheory.TameDesign.main D i).2,
    galois_condition_six_of D i (X.r i) fa.Conclusion2.2.1 hHG hR.good,
    GlobalTheory.T.blochKato_localCondition_all_localizations hP.bk hP.tate hP.euler D i,
    continuous_family_of D i (X.r i) hR.good,
    semisimple_family_of D i (X.r i) hR.good,
    hdec, hR.eps, GlobalTheory.T.completion_comparison_admissible_every_place_over D i, hR.shape, GlobalTheory.FontaineAdm.fontaineProperties_all_places D i,
    GlobalTheory.T.integral_tate_H2_top hP.tate D i, GlobalTheory.T.unramifiedClassFieldBound_of_artin hP.artin D i⟩
end GlobalTheory.SetPtOff
