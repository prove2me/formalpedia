-- Prove2me | solution 1 for GlobalTheory.HubX.Assembly.main_alt_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:30:35.322974+00:00
-- url     : https://prove2.me/submissions/36d3bdd5-6ed9-42e9-ad85-d2fe62a3bfe9

import Definitions.hex_1c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitBoundOfParams
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_DeRhamFamilyAway
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_16.hex_28.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HoldsAllStatement
import Definitions.hex_5b.hex_67.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_JointConditionsRangeBound
import Definitions.hex_73.hex_4c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HubXTypePrimeConditions
import Definitions.hex_90.hex_31.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RestPtAtQD
import Definitions.hex_23.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_MainAltAltMoreStatement
import Definitions.hex_c8.hex_c5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_JointCondH0WallOfCanon
import Definitions.hex_99.hex_a9.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RestPtOfPtFam
import Definitions.hex_70.hex_94.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_UnrCrysAtRangePrime
import Definitions.hex_8f.hex_9d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AmbAllGoodPointsStatement
import Definitions.hex_ee.hex_dc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_JointCondH0allCanon
import Definitions.hex_ca.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TrivialLocalCondition
import Definitions.hex_29.hex_46.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ImportsMoreExtra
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
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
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
import Theorems.hex_d1.hex_6d.Thm_GlobalTheory_CharCancel_main
import Theorems.hex_ad.hex_ae.Thm_GlobalTheory_ChiOneNoPt_main
import Theorems.hex_5c.hex_e8.Thm_GlobalTheory_ConsEveryFamilyWild_main
import Theorems.hex_62.hex_f2.Thm_GlobalTheory_CrysChiOne_main
import Theorems.hex_b9.hex_af.Thm_GlobalTheory_CrysFromGTwo_main
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_CycInertial_main
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_DeRhamSplit_main
import Theorems.hex_fb.hex_da.Thm_GlobalTheory_DecompForms_main
import Theorems.hex_ec.hex_3b.Thm_GlobalTheory_DepthZeroLoc_main
import Theorems.hex_cb.hex_d0.Thm_GlobalTheory_DepthZeroType_main
import Theorems.hex_31.hex_7f.Thm_GlobalTheory_DesignFromSize_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_2e.hex_1c.Thm_GlobalTheory_DualTwistCrys_main
import Theorems.hex_dd.hex_3e.Thm_GlobalTheory_GLq_HcRing_main
import Theorems.hex_99.hex_cc.Thm_GlobalTheory_GLq_Leibniz_main
import Theorems.hex_bf.hex_20.Thm_GlobalTheory_GLq_ResCuspProd_main
import Theorems.hex_54.hex_4f.Thm_GlobalTheory_GTwoTheta_main
import Theorems.hex_77.hex_10.Thm_GlobalTheory_GalSum_main
import Theorems.hex_b5.hex_1c.Thm_GlobalTheory_HCComm_main
import Theorems.hex_a5.hex_96.Thm_GlobalTheory_HeckeComp_main
import Theorems.hex_e5.hex_fb.Thm_GlobalTheory_HostJumpSets_main
import Theorems.hex_fe.hex_8c.Thm_GlobalTheory_HubFon_main
import Theorems.hex_87.hex_83.Thm_GlobalTheory_HubX_Assembly_main
import Theorems.hex_5c.hex_c6.Thm_GlobalTheory_HubX_SplitDecl_main
import Theorems.hex_a2.hex_73.Thm_GlobalTheory_HubX_SplitDecl_splitRowPrime_of
import Theorems.hex_f8.hex_c2.Thm_GlobalTheory_HubX_blockAndTorsionExponentBounds_canonicalHubData
import Theorems.hex_ca.hex_2b.Thm_GlobalTheory_HubX_jointCondH0all_canon_alt
import Theorems.hex_85.hex_67.Thm_GlobalTheory_HubX_jointCond_H0Wall_of_canon_alt
import Theorems.hex_6e.hex_7c.Thm_GlobalTheory_HubX_unrCrysAtRangePrime_alt
import Theorems.hex_e5.hex_81.Thm_GlobalTheory_InertiaLift_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_e1.hex_a2.Thm_GlobalTheory_InvariantBotOrTop_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_ce.hex_40.Thm_GlobalTheory_JumpDictRec_main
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
import Theorems.hex_74.hex_ea.Thm_GlobalTheory_NRows_Inputs_adm1
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_14.hex_ce.Thm_GlobalTheory_NRows_Parts_h41
import Theorems.hex_4c.hex_17.Thm_GlobalTheory_NRows_Parts_h42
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
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_ProductLeftMaps_main
import Theorems.hex_f1.hex_b5.Thm_GlobalTheory_ProofStatement_main
import Theorems.hex_04.hex_86.Thm_GlobalTheory_Proof_BlockDeterminant_main
import Theorems.hex_78.hex_38.Thm_GlobalTheory_Proof_LocalGlobalAssembly_main
import Theorems.hex_6a.hex_a2.Thm_GlobalTheory_Proof_pointObjects_transport_along_conjugation_over_fraction_field_main
import Theorems.hex_db.hex_eb.Thm_GlobalTheory_Pst_NoLogTheta_main
import Theorems.hex_31.hex_d8.Thm_GlobalTheory_PtCore_residualAbsIrredGoodPoint_of_residualIrred
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_47.hex_76.Thm_GlobalTheory_RepConjUniq_main
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_02.hex_bb.Thm_GlobalTheory_SimilarTranspose_main
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_0f.hex_06.Thm_GlobalTheory_SpanLoc_main
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_3d.hex_ff.Thm_GlobalTheory_SplitAdelic_main
import Theorems.hex_60.hex_45.Thm_GlobalTheory_SplitDecl_main
import Theorems.hex_71.hex_9b.Thm_GlobalTheory_SplittingAlgebra_main
import Theorems.hex_62.hex_cc.Thm_GlobalTheory_SublatticeFacts_main
import Theorems.hex_05.hex_e7.Thm_GlobalTheory_SummandJumps_main
import Theorems.hex_25.hex_b2.Thm_GlobalTheory_T_admissibleAtGoodPoints_of_coefRing_taken_at_live
import Theorems.hex_39.hex_c2.Thm_GlobalTheory_T_ambT2_of_deRham_family
import Theorems.hex_a0.hex_82.Thm_GlobalTheory_T_ambientType_conjugatePlace_at_splitPrime
import Theorems.hex_25.hex_57.Thm_GlobalTheory_T_fontaineAtPlacesOverL
import Theorems.hex_fa.hex_70.Thm_GlobalTheory_T_fontaine_quotient_degrees_of_ptFam
import Theorems.hex_06.hex_a2.Thm_GlobalTheory_T_joint_conditions_range_bound_alt
import Theorems.hex_3d.hex_ec.Thm_GlobalTheory_T_jump_closed_forall_d7
import Theorems.hex_5c.hex_53.Thm_GlobalTheory_T_unramifiedTrivialH1f_of_decl
import Theorems.hex_c1.hex_45.Thm_GlobalTheory_TameDesign_main
import Theorems.hex_99.hex_c6.Thm_GlobalTheory_TameFixedLift_main
import Theorems.hex_b7.hex_20.Thm_GlobalTheory_TypeBlockConj_main
import Theorems.hex_78.hex_fc.Thm_GlobalTheory_TypeBlockPf_main
import Theorems.hex_e6.hex_96.Thm_GlobalTheory_TypeUeHalf_main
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
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_restPt_atQD_alt
import Theorems.hex_c7.hex_ec.Thm_GlobalTheory_restPt_of_ptFam_aux41_oSplit
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_4a.hex_7d.Thm_PI_HJP_main
import Theorems.hex_41.hex_5e.Thm_PI_IntAdCpctOpenWork_main
import Theorems.hex_8a.hex_6c.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_QRG_main
import Theorems.hex_42.hex_9a.Thm_PI_UnitaryGroupMassFormula_HassePresH_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_cc.hex_74.Thm_UpperTheory_GalS_Parts_main
import Theorems.hex_99.hex_31.Thm_UpperTheory_GalS_hubX_typePrime_conditions_alt
import Theorems.hex_43.hex_af.Thm_UpperTheory_GalS_noLgc_alt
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
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.HubX GlobalTheory.HubX.Assembly
namespace GlobalTheory.HubX.Assembly
theorem _root_.solution : GlobalTheory.Published.FontaineBcris → Formalism.GaloisCohomology.LocalFinitenessK → GlobalTheory.TwSys.Cheb → ∀ (D : D7) (L : SizeData₂ D) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (R : KillingConditions.RowK) (C : NChoice D) (X : KillingConditions.HubData D) (c : ℝ) (CT : ℕ), GlobalTheory.HubX.Canon L HW R X → ParameterChoice' D L → 1 ≤ L.sc.L → 120 ≤ c → (CT : ℝ) ≤ L.sc.b → _root_.Formalism.MainNotions.AdmissibleParameterJ.AdmJAlt L → EmbeddingTypeJumps.ParametersPolynomiallyBounded L → _root_.Formalism.MainNotions.SumRepresentations.AdmAAlt D → _root_.Formalism.MainNotions.SumRepresentations.provisionFortyOne D → SumRepresentations.Conclusion42 D → SumRepresentations.ConclusionG5 D → SumRepresentations.ConclusionZ D → ResidualIrreducibleRankR D → GlobalTheory.SplitCoef.OSplit D → GlobalTheory.CoefDuty.TakenAll D → NChTie D C → GlobalTheory.PtCore.TriplesGood D → GlobalTheory.PtCore.SameTwist D C → GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary.BlockCharParam D → GlobalTheory.HubX.MuUnr D → GlobalTheory.HubX.DepthZeroG D → (∀ i, GoodR D.nd i (X.r i)) ∧ (∀ i, EmbeddingTypeJumps.AtQD i → ∀ π ∈ D.nd.Zgood i, RestPt i (X.r i) (X.ρ i) π) ∧ EmbeddingTypeJumps.FontaineSubOfSumsAtDistinguishedPrimes X.r X.ρ ∧ KillingConditions.DataAD L HW X R ∧ GlobalTheory.HubX.CondCB L X c ∧ KillingConditions.ConstantColumnBound L X c ∧ (∃ M0 h0 : ℕ, GlobalTheory.HubX.JointCond_H0Wall D HW F X M0 h0) ∧ (∀ i, D.nd.l i ∉ TwistedPlaces.gset D → ∀ π ∈ D.nd.Zgood i, RestPt i (X.r i) (X.ρ i) π) ∧ (∀ i, KillingConditions.RangeAD L X.exc (D.nd.l i) → ∀ π, ∃ M0 h0 : ℕ, JointConditionTameBound D HW F i (X.r i) π M0 h0 (X.cB i)) ∧ (∀ i : D.nd.Loc, TwistedPlaces.TwLoc D i → D.nd.l i ∉ TwistedPlaces.gset D → KillingConditions.RangeAD L X.exc (D.nd.l i) → TwistedPlaces.SplitK D (D.nd.l i) → (∀ hJ : AdmissibleParameterJ.ConclusionJa D, EmbeddingTypes.hypDecl i (X.dc i) (Exists.choose hJ)) ∧ (∀ v ∈ placesOver D.host.E (D.nd.l i), v.asIdeal.ramificationIdx ℤ = 1) ∧ (∀ ep, EmbeddingTypes.ambTypeD (D := D) i ep) ∧ (∀ π ∈ D.nd.Zgood i, EmbeddingTypes.UnramifiedTrivialH1f (D := D) i (X.dc i) ∧ EmbeddingTypes.ambDual (D := D) i (X.ρ i) π (X.dc i) ∧ EmbeddingTypes.ambT2 (D := D) i (X.ρ i) π (X.dc i) ∧ EmbeddingTypes.ambW (D := D) i (X.ρ i) π (X.dc i) ∧ EmbeddingTypes.ambFil (D := D) i (X.r i) (X.ρ i) π (X.dc i) ∧ EmbeddingTypes.H1fFiniteRankTorsion (D := D) i (X.ρ i) π (X.dc i) ∧ LargeLevelLemmas.adm51 (D := D) i (X.r i) (X.ρ i) π ∧ ∃ M0 h0 : ℕ, GlobalTheory.HubX.DecompositionInvariantsCondition D HW i (X.ρ i) π (X.dc i) (X.c0 i) M0 h0) ∧ (∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)), (D.nbr i w hw).Kw.1 ≤ Loc.MaximalUnramifiedExtension (D.nd.l i)) ∧ ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) (Ce : TruncatedSeriesCountingIdentities.CoefExt D i w hw), Ce.IsGood → ∀ x : D.nd.X i, IsCrys (Br.PD D.loc D.nbr i w hw) (matRep (TruncatedSeriesCountingIdentities.locC Ce (rDuO D.nd i (X.r i) x)))) ∧ KillingConditions.SignatureChoiceCondition X.ρ C ∧ (∀ (i : D.nd.Loc) (k : Fin 2), TwistedPlaces.TwLoc D i → D.nd.l i = D.host.g k → HG D.nd D.naut i → GoodR D.nd i (X.r i) ∧ (∀ π ∈ D.nd.Z i, IsRhoOf D.nd i π (X.ρ i π) ∧ IsSSRep (rhoChiK D i (X.ρ i π))) ∧ ∃ (s S : ℕ) (sg : HeightOneSpectrum (𝓞 D.host.E) → Bool) (U : HeightOneSpectrum (𝓞 D.host.E) → Finset ℤ), X.eta + D.R.t + 1 < s ∧ CT * ((s + S) * (D.R.nV + 1) ^ 2 + (D.R.nV + 1) ^ 3) < D.host.g k ∧ PairedCharacterCondition.SignOK i sg ∧ PairedCharacterCondition.HostJ i (X.r i) X.eta s S sg U) ∧ (X.eta : ℝ) ≤ 2 * L.etaSz := by
  intro hFB hLF hCh D L HW F R C X c CT hX hPm hL hc hCT hAJ hAP hAA h41 h42 hG5 hZ hRB hOS hTA hNT hTG hST hBC hMU hDZ
  have hJ : AdmissibleParameterJ.JumpConditions L := _root_.GlobalTheory.T.jump_closed_forall_d7 D L hAJ
  have hG2 : _root_.Formalism.MainNotions.AdmissibleParameterJ.DeRhamFamilyAwayAlt D := hAJ.1
  have htie : SumRepresentations.tie0 D := hAA.1
  have had1 : SumRepresentations.adm1 D := hAA.2.2.1
  have had2 : _root_.Formalism.MainNotions.SumRepresentations.adm2_alt D := hAA.2.2.2.1
  have had5 : SumRepresentations.adm5 D := hAA.2.2.2.2.2.2
  have hFont : ∀ i, TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL (D := D) i := GlobalTheory.T.fontaineAtPlacesOverL D
  have hfam : GlobalTheory.PtCore.PtFam D X.r X.ρ := hX.fam
  have hcB : ∀ i, GlobalTheory.HubLoc.cBnum (D.nd.l i) ⌊2 * L.sc.b⌋₊ D.R.t (4 * D.R.n * D.R.nV) ≤ X.cB i := by
    intro i; rw [hX.cB]; exact le_rfl
  have hCl := _root_.GlobalTheory.T.joint_conditions_range_bound_alt hFB hLF D HW F L X (fun L' h => _root_.GlobalTheory.T.jump_closed_forall_d7 D L' h) hAJ hAP h41 hOS hfam hcB
  have hRes : GlobalTheory.PtCore.ResAbsIrr D := GlobalTheory.PtCore.residualAbsIrredGoodPoint_of_residualIrred D hRB
  have hGPR : GlobalTheory.PtCore.GoodPtRow D := GlobalTheory.Proof.LocalGlobalAssembly.main D htie h42 hZ
  have hLgc : _root_.UpperTheory.GalS.NoCondition D := _root_.UpperTheory.GalS.noLgc_alt D htie had1 had2 had5
  have hCC := GlobalTheory.HubX.blockAndTorsionExponentBounds_canonicalHubData D L HW R X hX hL c hc
  have hTP := _root_.UpperTheory.GalS.hubX_typePrime_conditions_alt D L HW R X hX hPm hJ hAP hG5 hLgc hDZ CT hCT
  refine ⟨hfam.good, _root_.GlobalTheory.restPt_atQD_alt hFB D X.r X.ρ hfam h41 hOS,
    _root_.GlobalTheory.T.fontaine_quotient_degrees_of_ptFam hFB D L hG2 hJ.1 X.r X.ρ hfam, hX.data, hCC.1, hCC.2,
    _root_.GlobalTheory.HubX.jointCond_H0Wall_of_canon_alt hFB D L HW R X hX F hJ h41 hFont,
    _root_.GlobalTheory.restPt_of_ptFam_aux41_oSplit hFB D X.r X.ρ hfam h41 hOS, hCl.2.1, ?_,
    GlobalTheory.JointSix.main hCh D C X.r X.ρ hfam hNT hTG hST hGPR hRes, hTP.1, hTP.2⟩
  intro i hTw hg hr hs
  have hsp := GlobalTheory.HubX.SplitDecl.splitRowPrime_of (L := L) (X := X) i hg hr hs
  have hUC := _root_.GlobalTheory.HubX.unrCrysAtRangePrime_alt hFB D L X hfam.good htie had2 had5 hG2 hBC hMU i hTw hg hr hs
  refine ⟨fun hJa => (GlobalTheory.HubX.SplitDecl.main D L HW R X hX hJa i hTw hg hr hs).1,
    (GlobalTheory.HubX.SplitDecl.main D L HW R X hX hJ.1 i hTw hg hr hs).2,
    fun ep => GlobalTheory.T.ambientType_conjugatePlace_at_splitPrime D i ep hsp, ?_, hUC.1, hUC.2⟩
  intro π hπ
  have h78 := _root_.GlobalTheory.T.ambT2_of_deRham_family hFB D L X hG2 hJ.1 hJ.2.2.1 hfam i hg π hπ
  exact ⟨GlobalTheory.T.unramifiedTrivialH1f_of_decl D i (X.dc i), hCl.2.2.1 i hg π hπ, h78.1, h78.2.1, h78.2.2.1, hCl.2.2.2 i π,
    GlobalTheory.T.admissibleAtGoodPoints_of_coefRing_taken_at_live hCh D X hTA hRes hfam i π hπ,
    _root_.GlobalTheory.HubX.jointCondH0all_canon_alt hFB D L HW R X hX hJ h41 hFont i hTw hg hr hs π hπ⟩
end GlobalTheory.HubX.Assembly
