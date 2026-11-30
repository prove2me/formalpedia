-- Prove2me | solution 1 for PositivityTheory.Xgn.A_s_blowupfibre.inertiaDeg_eq_relDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:59:03.932877+00:00
-- url     : https://prove2.me/submissions/6ec36e62-4fd2-4a68-a065-0aab9917a41f

import Mathlib
import Definitions.hex_09.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreDegreeCut
import Definitions.hex_e5.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpFibreSemilocal
import Definitions.hex_21.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocCentreDom
import Definitions.hex_32.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocFamilyFinite
import Definitions.hex_31.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocFibreFinite
import Definitions.hex_c4.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocFibreMinimal
import Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocFinite
import Definitions.hex_50.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocInChart
import Definitions.hex_b2.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocLocalization
import Definitions.hex_b6.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocMaxCentre
import Definitions.hex_6c.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocMax
import Definitions.hex_ba.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocMaxPoint
import Definitions.hex_ce.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocPointLoc
import Definitions.hex_7d.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocPointMax
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingFrac
import Definitions.hex_57.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingInj
import Definitions.hex_ac.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingIso
import Definitions.hex_39.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpColonFinite
import Definitions.hex_49.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingDimLe
import Definitions.hex_52.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingIsLocal
import Definitions.hex_15.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingLocal
import Definitions.hex_6d.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingMem
import Definitions.hex_88.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingNoetherian
import Definitions.hex_9b.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleHomLoc
import Definitions.hex_e1.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PChartsInColon
import Definitions.hex_ea.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPowSpanFinrankBounded
import Definitions.hex_fa.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPrincipalReductionOfBoundedGens
import Definitions.hex_1e.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMultiHomogPrimeAvoid
import Definitions.hex_c3.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialIdealCorresp
import Definitions.hex_c3.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PPFDegree
import Definitions.hex_3b.hex_b1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSBlowupfibre
import Theorems.hex_0d.hex_cf.Thm_PositivityTheory_Xgn_A_s_blowupfibre_inertiaDeg_eq_relfinrank
import Theorems.hex_bc.hex_79.Thm_PositivityTheory_Xgn_A_s_blowupfibre_exists_residue_hom
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_cf.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_proof_e9bfb864d7e9
import Theorems.hex_e9.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_proof_d61a65c793bb
import Theorems.hex_23.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_proof_91cbdf9130a4
import Theorems.hex_84.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_proof_788f8a1a83b2
import Theorems.hex_b0.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_proof_e0340555c578
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_25.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_proof_4a0254b94345
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_proof_430964d65828
import Theorems.hex_fc.hex_48.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_proof_bc085c65b8cd
import Theorems.hex_76.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_proof_2cb040962af2
import Theorems.hex_ce.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_proof_ecf8ad090624
import Theorems.hex_38.hex_76.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_proof_059e7dc472f4
import Theorems.hex_92.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_proof_a61ca187712b
import Theorems.hex_c5.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_proof_7031e1a11260
import Theorems.hex_f8.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_proof_70e6ef43d2f0
import Theorems.hex_b6.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_proof_a93d885aebf6
import Theorems.hex_a2.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_proof_c5f44b3a0cb0
import Theorems.hex_ec.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_proof_3f3db06eb8f6
import Theorems.hex_a8.hex_46.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_proof_7c9b0279ef2d
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_99.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_proof_8e68944cb141
import Theorems.hex_1e.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_proof_ad209974f87b
import Theorems.hex_1d.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_proof_878b39cc99c3
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659
import Theorems.hex_0a.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_proof_75a7cbad319e
import Theorems.hex_2d.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_proof_50f5ecdcc75d
import Theorems.hex_eb.hex_07.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_proof_0a47e7848016
import Theorems.hex_04.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_proof_175cae7f6f64
import Theorems.hex_a9.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_proof_9b289c5f4e63
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_9f.hex_96.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_contractFracMap_algebraMap_39d4c423cc7f
import Theorems.hex_07.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_AssociatedMultiHomogPrime_proof_749a219c930b
import Theorems.hex_5b.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_AvoidingFormExists_proof_39d2ee9f3bcd
import Theorems.hex_57.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlockAdjoinPrime_proof_5bce0e875870
import Theorems.hex_b6.hex_71.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpColonFinite_proof_be0dc3ad9ebf
import Theorems.hex_7d.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpDecomposition_proof_b4e6cb9e488f
import Theorems.hex_fe.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpFibreSemilocal_proof_241ad1aa6e7f
import Theorems.hex_3b.hex_45.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpLocRingFrac_proof_b96bf8b08e3e
import Theorems.hex_51.hex_51.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpLocRingInj_proof_ef86a35d1114
import Theorems.hex_64.hex_db.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpLocRingIso_proof_5cfc45b6210d
import Theorems.hex_80.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpLocalChart_proof_fd5cbf2af6f5
import Theorems.hex_f3.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpModel_proof_fb0e574579b4
import Theorems.hex_5c.hex_03.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocCentreDom_proof_f5c727592e3b
import Theorems.hex_39.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFamilyFinite_proof_8b7f7c8af0f9
import Theorems.hex_bd.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_proof_0e338982992c
import Theorems.hex_91.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreMinimal_proof_e57517b8bf50
import Theorems.hex_2d.hex_98.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFinite_proof_53bc4d6aee4e
import Theorems.hex_0b.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_proof_2078caeb67c4
import Theorems.hex_e9.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocLocalization_proof_f5e188326c22
import Theorems.hex_59.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocMaxCentre_proof_767873b3e9df
import Theorems.hex_bc.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocMaxPoint_proof_83aadd59357e
import Theorems.hex_30.hex_79.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocMax_proof_484ee1379727
import Theorems.hex_51.hex_03.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocPointLoc_proof_41fbb6b43f3a
import Theorems.hex_a7.hex_67.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocPointMax_proof_64e71f39629f
import Theorems.hex_63.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ChartsInColon_proof_25bc2843c97f
import Theorems.hex_f2.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ColonMultiHomog_proof_89514dc80a8c
import Theorems.hex_9c.hex_66.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumberLE_proof_387d54420c16
import Theorems.hex_26.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumber_proof_6bf074de633c
import Theorems.hex_51.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByEffectiveDivisor_proof_d4a5ba733edb
import Theorems.hex_79.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByForm_proof_b44260dcf444
import Theorems.hex_54.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutPieces_proof_0d2ae38a67a0
import Theorems.hex_12.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTClosure_proof_64088810f424
import Theorems.hex_13.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTEventuallyConst_proof_42eb709a2798
import Theorems.hex_1d.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTOfUnitSteps_proof_41122ca94b7b
import Theorems.hex_f9.hex_17.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DiffStepExpansion_proof_58c438165979
import Theorems.hex_e8.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimStrictDrop_proof_15777780f510
import Theorems.hex_1d.hex_63.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimensionInequalityOneGenerator_proof_93f0813fac2e
import Theorems.hex_4a.hex_84.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimensionInequality_proof_859d4d5804d4
import Theorems.hex_1a.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleFiniteSupport_proof_010201f3d63e
import Theorems.hex_8f.hex_54.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleHomLoc_proof_965f57ab2849
import Theorems.hex_80.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleMul_proof_5282581d8898
import Theorems.hex_cb.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EffectiveCase_proof_2840aa95fc22
import Theorems.hex_53.hex_11.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EffectiveShift_proof_646ba4495f03
import Theorems.hex_09.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EventualValueFacts_proof_11bc4474d04d
import Theorems.hex_11.hex_72.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepHilb_proof_9860939069fd
import Theorems.hex_cb.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepLength_proof_86d6f2aa590e
import Theorems.hex_88.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericCycleCorresp_proof_721ec022f47c
import Theorems.hex_5e.hex_24.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericDimBound_proof_f8c74c67c7b2
import Theorems.hex_1e.hex_35.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericFibProps_proof_2daf7a7447fa
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericPieceRank_proof_7cb93377162e
import Theorems.hex_ad.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceFree_proof_1de8e556616d
import Theorems.hex_8f.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceQuot_proof_ce5357543371
import Theorems.hex_a3.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbDegBound_proof_217df29a6fd6
import Theorems.hex_79.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnCut_proof_a651fe2909d2
import Theorems.hex_51.hex_47.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnVanishBlock_proof_30f55825ab61
import Theorems.hex_99.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingDimLe_proof_8968aad88494
import Theorems.hex_26.hex_15.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingIsLocal_proof_8e011bebbdfd
import Theorems.hex_27.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingLocal_proof_56cc4fc2aa55
import Theorems.hex_1b.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingMem_proof_dab172b54b86
import Theorems.hex_34.hex_82.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingNoetherian_proof_9857bc3e5586
import Theorems.hex_df.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAddFirst_proof_325536bdb97b
import Theorems.hex_5e.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAssoc_proof_dc97b3a45d1b
import Theorems.hex_5e.hex_88.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumOfFiltration_proof_3beeaac7352f
import Theorems.hex_a3.hex_99.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumVanish_proof_7f139f099c8c
import Theorems.hex_0d.hex_68.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MaximalIdealHeightFG_proof_60a444887d99
import Theorems.hex_06.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MinimalPrimeMultiHomog_proof_00f169244e2b
import Theorems.hex_ca.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MixedDiffLinear_proof_c8fa9d60a210
import Theorems.hex_41.hex_40.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_proof_af70a5a37a53
import Theorems.hex_77.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultiHomogPrimeAvoid_proof_8d480906f16e
import Theorems.hex_62.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultiHomogPrimeCriterion_proof_5052a3ab7930
import Theorems.hex_8f.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PolynomialDimensionInequality_proof_89ba4b9d3891
import Theorems.hex_e8.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PolynomialPrimeOverZeroHeight_proof_17c289546d57
import Theorems.hex_10.hex_73.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PowSpanFinrankBounded_proof_966a85046c94
import Theorems.hex_21.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrimeFiltration_proof_b2d01b14f6ac
import Theorems.hex_44.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_proof_3e311e810e0a
import Theorems.hex_9e.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_QuotientHeightAddOne_proof_4b05c001e684
import Theorems.hex_70.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ReesAlgebraDim_proof_1bf2fe786d2b
import Theorems.hex_c6.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_RelevantDimGe_proof_edf5b5ec95d4
import Theorems.hex_31.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Representative_proof_61b56da860aa
import Theorems.hex_b4.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ShiftByUniformiser_proof_6c6707f798bb
import Theorems.hex_94.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialCycleEval_proof_017382fa96cd
import Theorems.hex_23.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialDimBound_proof_548075edbce9
import Theorems.hex_27.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealCorresp_proof_bd738eb41ba7
import Theorems.hex_77.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealMultiHomog_proof_41306882bd1b
import Theorems.hex_79.hex_79.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealSurj_proof_5a2bf0b15861
import Theorems.hex_32.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialMultAt_proof_48501fc8ffc0
import Theorems.hex_70.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialPieceRank_proof_72f9ec9b0a7a
import Theorems.hex_1c.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialQuotDim_proof_5536281ab8d6
import Theorems.hex_0c.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SupSpanMultiHomog_proof_861d53cbe2c3
import Theorems.hex_07.hex_32.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TopDimMinimal_proof_02dfc18e0d04
import Theorems.hex_fc.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_UniformiserCase_proof_3d83087b97ab
import Theorems.hex_4c.hex_02.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VerticalDivisorsCommute_proof_79421367f623
import Theorems.hex_ca.hex_24.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomog_liftForm_0010deaac07c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_s_blowupfibre
open GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.FieldNumbers MvPolynomial
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
namespace PositivityTheory.Xgn.A_s_blowupfibre
theorem _root_.solution {O k K : Type} [CommRing O] [Field k] [Fintype K] [DecidableEq K]
    {ι : K → Type} {J : Type}
    (π : O →+* k) (hπ : Function.Surjective π) (P W : Ideal (MRing ι O)) [P.IsPrime]
    (hPW : P ≤ W) (u : J → MRing ι O) (W' : Ideal (MRing (extIdx ι J) O))
    (hbl : blowUpOf P u ≤ W') (hW' : W'.comap (liftForm (ι := ι) (J := J) (R := O)) = W)
    (V' : Ideal (MRing (extIdx ι J) k)) [V'.IsPrime]
    (hV' : ∀ f : MRing (extIdx ι J) O, MvPolynomial.map π f ∈ V' ↔ f ∈ W')
    (h : blowUpOverLoc P W u ≤ blowUpLocRing P u W') (𝔫 : Ideal (blowUpOverLoc P W u))
    (h𝔫 : 𝔫.IsMaximal)
    (hloc : letI := (Subring.inclusion h).toAlgebra
      haveI := h𝔫.isPrime
      IsLocalization.AtPrime (blowUpLocRing P u W') 𝔫) :
    𝔫.inertiaDeg (homLocRing P W) = relDeg Function.Embedding.some V' := by
  let _ := (Subring.inclusion h).toAlgebra
  have := h𝔫.isPrime
  have : (blowUpOf P u).IsPrime := RingHom.ker_isPrime _
  have hml : ∀ f : MRing ι O, (MvPolynomial.map π (liftForm (J := J) f) : MRing (extIdx ι J) k) =
      rename (blockIncl Function.Embedding.some (extIdx ι J)) (MvPolynomial.map π f) :=
    fun f => MvPolynomial.map_rename _ _ _
  let V : Ideal (MRing ι k) := contractPrime Function.Embedding.some V'
  have : V.IsPrime := contractPrime.isPrime Function.Embedding.some V'
  have hV : ∀ f : MRing ι O, MvPolynomial.map π f ∈ V ↔ f ∈ W := fun f => by
    rw [← hW', Ideal.mem_comap, ← hV', hml]
    rfl
  have hW : W.IsPrime := by
    have : W = V.comap (MvPolynomial.map π) := by
      ext f; rw [Ideal.mem_comap, hV]
    rw [this]
    exact Ideal.comap_isPrime _ _
  obtain ⟨ρ, hρ, hρu, hρr⟩ := exists_residue_hom π hπ (blowUpOf P u) W' hbl V' hV'
  obtain ⟨ρA, hρA, -, hρAr⟩ := exists_residue_hom π hπ P W hPW V hV
  obtain ⟨φ, hφ⟩ := BlowUpLocRingIso.proof O K ι J P u W' hbl
  let ρ' : blowUpLocRing P u W' →+* FractionRing (MRing (extIdx ι J) k ⧸ V') :=
    ρ.comp φ.symm.toRingHom
  let τ : blowUpOverLoc P W u →+* FractionRing (MRing (extIdx ι J) k ⧸ V') :=
    ρ'.comp (algebraMap (blowUpOverLoc P W u) (blowUpLocRing P u W'))
  have hτ : ∀ b, τ b = ρ' (algebraMap (blowUpOverLoc P W u) (blowUpLocRing P u W') b) := fun _ => rfl
  have hker : ∀ b, b ∈ 𝔫 ↔ τ b = 0 := by
    intro b
    rw [← not_iff_not, ← Ideal.mem_primeCompl_iff,
      ← IsLocalization.AtPrime.isUnit_to_map_iff (blowUpLocRing P u W') 𝔫 b]
    refine ⟨fun hb => (hb.map ρ').ne_zero, fun hb => ?_⟩
    have := (hρu _ hb).map φ
    simpa using this
  refine inertiaDeg_eq_relfinrank _ _ τ 𝔫 hker (fun z => ?_) (fun z => ?_)
  · refine (hρr z).trans ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj 𝔫.primeCompl (φ y)
      obtain ⟨t, m, hm, htm⟩ := h𝔫.exists_inv s.2
      refine ⟨b * t, ?_⟩
      have h1 : τ t * τ s = 1 := by
        rw [← map_mul, ← add_zero (τ _), ← (hker m).mp hm, ← map_add, htm, map_one]
      have h2 : ρ y * τ s = τ b := by
        rw [hτ, hτ, ← hbs, map_mul]
        congr 1
        show _ = ρ (φ.symm (φ y))
        rw [RingEquiv.symm_apply_apply]
      rw [map_mul, ← h2, mul_assoc, mul_comm (τ s), h1, mul_one]
    · rintro ⟨b, rfl⟩
      exact ⟨_, rfl⟩
  · have hcomp : ∀ a : homLocRing P W, τ (algebraMap _ _ a) =
        contractFracMap Function.Embedding.some V' (ρA a) := by
      rintro ⟨a, ha⟩
      obtain ⟨b, f, g, hf, hg, hgW, rfl⟩ := (HomLocRingMem.proof O K ι P W hW hPW a).mp ha
      have hgl : liftForm (J := J) g ∉ W' := fun hm => hgW (by rw [← hW']; exact hm)
      have h1 := hφ (liftMDeg b) _ _ (isMultiHomog_liftForm hf) (isMultiHomog_liftForm hg) hgl
      rw [blowUpEval_liftForm, blowUpEval_liftForm] at h1
      have h2 : φ.symm (algebraMap (blowUpOverLoc P W u) (blowUpLocRing P u W')
          (algebraMap (homLocRing P W) (blowUpOverLoc P W u) ⟨_, ha⟩)) =
          ⟨_, Subring.subset_closure ⟨liftMDeg b, _, _, isMultiHomog_liftForm hf,
            isMultiHomog_liftForm hg, hgl, rfl⟩⟩ := by
        rw [RingEquiv.symm_apply_eq]
        exact Subtype.ext h1.symm
      have h3 := congrArg (contractFracMap Function.Embedding.some V') (hρA ⟨_, ha⟩ f g hgW rfl)
      refine Eq.trans ?_ h3.symm
      refine (congrArg ρ h2).trans ((hρ _ _ _ hgl rfl).trans ?_)
      rw [hml, hml, ← contractFracMap_algebraMap, ← contractFracMap_algebraMap, ← map_div₀]
      rfl
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a, rfl⟩ := (hρAr w).mp hw
      exact ⟨a, hcomp a⟩
    · rintro ⟨a, rfl⟩
      exact ⟨ρA a, (hρAr _).mpr ⟨a, rfl⟩, (hcomp a).symm⟩
end PositivityTheory.Xgn.A_s_blowupfibre
