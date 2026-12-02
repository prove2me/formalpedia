-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.VbLimit.log_nbarQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:26:35.997513+00:00
-- url     : https://prove2.me/submissions/104bf5ae-8b91-4e68-83c7-3e41b22dc687

import Mathlib
import Definitions.hex_45.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesLimitTVb
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Definitions.hex_60.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarSmooth
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Definitions.hex_cf.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralTendstoOffDivisorStatement
import Definitions.hex_47.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsMeasurableDominatingFunctionStatement
import Definitions.hex_5c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionOfPotentialOnModelStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_a2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotentialStatement
import Definitions.hex_c6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralModelFormulaStatement
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_5f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2Statement
import Definitions.hex_81.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StokesLimitStatementHolds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_e4.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_AnalyticDerivBound_proof_c4dc9482a97a
import Theorems.hex_c6.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_AgreementOnBase_proof_f087b8a0d83e
import Theorems.hex_da.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ArgumentConvergenceC2_proof_4a6c20ab161b
import Theorems.hex_95.hex_76.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdCocycle_proof_1939a6401901
import Theorems.hex_c0.hex_91.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdComparison_proof_c1db31e08c0c
import Theorems.hex_b1.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdDivides_proof_c0e4ba8a6a3b
import Theorems.hex_13.hex_34.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdEqHolo_proof_c4d675f29157
import Theorems.hex_db.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdMetric_proof_d67afcc0edb7
import Theorems.hex_8d.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdNormCont_proof_24f6a2158d7b
import Theorems.hex_e0.hex_67.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdPartition_proof_adb190f953a3
import Theorems.hex_03.hex_53.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdSectionProps_proof_3b84eaaf128f
import Theorems.hex_fc.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdTransition_proof_448825b219c5
import Theorems.hex_fd.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdWeight_proof_238f97819502
import Theorems.hex_fd.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BddOnInner_proof_bd9bc93a40cd
import Theorems.hex_e2.hex_33.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BoundingKaehler_proof_d930c8e4e1f9
import Theorems.hex_ba.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_proof_0c8fb9e5ac31
import Theorems.hex_33.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ChartCont_proof_6c6a36e601a3
import Theorems.hex_24.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_CoefficientLimit_proof_089fa98b051a
import Theorems.hex_05.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceRate_proof_cb615c5b80b4
import Theorems.hex_fc.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceSigned_proof_f96141aa57a0
import Theorems.hex_bd.hex_da.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Convergence_proof_691af8b7568f
import Theorems.hex_ba.hex_88.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_CoordDivDivisible_proof_b38c10e5f4e0
import Theorems.hex_44.hex_13.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_proof_760188f596ab
import Theorems.hex_dd.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergyStep_proof_a673b9071a38
import Theorems.hex_33.hex_37.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergySum_proof_8c8ac0b7b261
import Theorems.hex_ba.hex_56.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GluedLocal_proof_1f9a6e3b0adb
import Theorems.hex_e9.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_proof_7944c6e6857e
import Theorems.hex_23.hex_78.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_proof_677063f20d22
import Theorems.hex_ea.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassStep_proof_df79366f62ba
import Theorems.hex_f2.hex_41.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassZero_proof_49a86321ab0c
import Theorems.hex_2e.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_HyperplaneDivisible_proof_ecafc15bc32a
import Theorems.hex_87.hex_64.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_IndicatorSmooth_proof_61ec985811eb
import Theorems.hex_d2.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_KaehlerBound_proof_2363d5ba854f
import Theorems.hex_40.hex_73.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaEEnergy_proof_2beeb7265b6f
import Theorems.hex_6d.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaEScale_proof_d168d9ba0178
import Theorems.hex_fc.hex_64.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETailLog_proof_94fe24983c2c
import Theorems.hex_b1.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETailMass_proof_72174bf87da1
import Theorems.hex_d8.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETruncMass_proof_8e474d5f0b00
import Theorems.hex_a6.hex_86.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETruncTail_proof_c044bae51908
import Theorems.hex_ad.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETrunc_proof_5212c3b3aba7
import Theorems.hex_45.hex_af.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaEWeight_proof_3971fc7b5784
import Theorems.hex_92.hex_76.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LinearWeights_proof_f4b36411ee7f
import Theorems.hex_24.hex_66.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListMonoDens_proof_9a701aa400ac
import Theorems.hex_eb.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListMonoRaise_proof_be7c24407282
import Theorems.hex_d1.hex_26.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListMono_proof_5d9fed4503cb
import Theorems.hex_49.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListProductMass_proof_daec4b32ad5d
import Theorems.hex_af.hex_94.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListTailLogSmooth_proof_fb4ea2d2fb1f
import Theorems.hex_90.hex_90.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListTailLog_proof_0a958d35ec83
import Theorems.hex_66.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LocDensContOnOpen_proof_af105f7e9a66
import Theorems.hex_f5.hex_57.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LogNormHolo_proof_643c939e1b41
import Theorems.hex_85.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LogNormSecIntegrable_proof_371e8573084f
import Theorems.hex_0c.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_MIntMonoOfDensLe_proof_e24f26440b1e
import Theorems.hex_7d.hex_15.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_MIntegrableOfDensLe_proof_a4ac331657bb
import Theorems.hex_d1.hex_69.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_NormSqSmooth_proof_cc9bd976bb33
import Theorems.hex_f5.hex_db.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_PolynomialInWeights_proof_a5f6052fbb41
import Theorems.hex_8f.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ProductBounds_proof_6585fccd35e0
import Theorems.hex_ff.hex_08.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_PropertyF_proof_b406e2a1545b
import Theorems.hex_e2.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegRCont_proof_93931a289ddd
import Theorems.hex_03.hex_59.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegSection_proof_404a69e555fe
import Theorems.hex_02.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegYoDense_proof_80c89e6be72f
import Theorems.hex_b8.hex_74.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegularisedMonotone_proof_5ddbb8bc7102
import Theorems.hex_95.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegularizedMaxConvergenceC2_proof_f4030eb08b08
import Theorems.hex_ea.hex_19.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_proof_6ba6312758e1
import Theorems.hex_6c.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemPullback_proof_4482fdd949f5
import Theorems.hex_5e.hex_27.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailBound_proof_a533f54de78b
import Theorems.hex_b8.hex_76.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_proof_a186afd20113
import Theorems.hex_89.hex_62.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailShift_proof_4face5c3e8e3
import Theorems.hex_6a.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TelescopingFamily_proof_620a6ef5de6f
import Theorems.hex_f9.hex_29.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Telescoping_proof_3d108e34d8f5
import Theorems.hex_70.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_UniformIntegrability_proof_c7184929e6f3
import Theorems.hex_4f.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_proof_048721d1c844
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_3f.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_ChartBounds_proof_40793fde9b4d
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_50.hex_83.Thm_P2M_GroundTheory_Heights__Heights_DualCurvePoint_proof_d87a098d5be3
import Theorems.hex_aa.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_GramEntryDeriv_proof_6d21669f8b15
import Theorems.hex_8e.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_proof_0b345c655c4f
import Theorems.hex_ed.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_proof_6391c2b346d6
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_0c.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombExpand_proof_7b99b1a66983
import Theorems.hex_59.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombLimit_proof_fca2b6edb28d
import Theorems.hex_31.hex_93.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_AnalyticImplicitChart_proof_243fc403b1d4
import Theorems.hex_7e.hex_92.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_CriticalFlatNotInjective_proof_f80efec1da54
import Theorems.hex_4d.hex_81.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_GermFiniteProjection_proof_717bd219ddcc
import Theorems.hex_da.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_HolomorphicKernelFibre_proof_df2bd597bf1a
import Theorems.hex_f7.hex_64.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_InjectiveHolomorphicInverse_proof_0b742c511c74
import Theorems.hex_0a.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_InjectiveHolomorphicJacobianNeZero_proof_bcf6e9d8a02c
import Theorems.hex_5e.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_RegularLocusDense_proof_ee86a3a1f765
import Theorems.hex_61.hex_82.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_ChartLeviThGe_proof_8dd34c3fa381
import Theorems.hex_ff.hex_39.Thm_P2M_GroundTheory_Heights__Heights_InjectiveHolomorphicDerivNeZero_proof_0e516cf86a2c
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9
import Theorems.hex_6f.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFHoriz_proof_6881e5826e1b
import Theorems.hex_b4.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjLineFlag_proof_0ad55c9298fb
import Theorems.hex_6c.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_InvEntryBound_proof_a14a7dfcd888
import Theorems.hex_06.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_InvEntryDeriv_proof_53682d2e3ca1
import Theorems.hex_7d.hex_81.Thm_P2M_GroundTheory_Heights__Heights_LogDetGramDeriv_proof_744363b5faa9
import Theorems.hex_e1.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ChartVelLift_proof_48feee9bc282
import Theorems.hex_b9.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsPotLaplacian_proof_8f110261dda5
import Theorems.hex_03.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_proof_2515a286e059
import Theorems.hex_83.hex_78.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HoloInjDerivInj_proof_d7bf23f101fa
import Theorems.hex_46.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_InvDerivDecay_proof_df326dbb8b19
import Theorems.hex_c2.hex_98.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianDecayZero_proof_0954bde49798
import Theorems.hex_28.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianLogGrowth_proof_9994d7304fbb
import Theorems.hex_4f.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LevelSetLocalInj_proof_13d254e38b83
import Theorems.hex_ab.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreFinite_proof_fae1541c7fe7
import Theorems.hex_9c.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_prod_norm_zpow_add_sum_3961090c834d
import Theorems.hex_91.hex_75.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_proof_93d8103c37be
import Theorems.hex_1c.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuSheetLeviNonneg_proof_30139c7232ad
import Theorems.hex_6f.hex_07.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarSmooth_hermOfFun_h_of_mem_7e8e536b4be4
import Theorems.hex_54.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarSmooth_proof_39e3e5480b1a
import Theorems.hex_0c.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ProjHoloLocal_proof_f76c2727c02a
import Theorems.hex_23.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ProjLineAmple_proof_144eb0aa8e30
import Theorems.hex_ac.hex_03.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ProjSmoothAlong_proof_6f90536cce0a
import Theorems.hex_6f.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PushDown_proof_4c1d2e47dc3b
import Theorems.hex_54.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_proof_bb0a75628da6
import Theorems.hex_ba.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_TpCuspIntegrable_proof_c6fa169fd8ca
import Theorems.hex_61.hex_05.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_proof_98f7e1cbdfbe
import Theorems.hex_a4.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_proof_c2870cc35169
import Theorems.hex_2b.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRep_h_a567715cdacf
import Theorems.hex_9e.hex_62.Thm_P2M_GroundTheory_Heights__Heights_MatrixDetDeriv_proof_956b2a556dd4
import Theorems.hex_5c.hex_93.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_NbarLeviChartReg_proof_de2a4fa6e61a
import Theorems.hex_9a.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_RefChartDisc_proof_bc53e692a075
import Theorems.hex_12.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_GenericFibreDim_proof_78a7cae5f150
import Theorems.hex_02.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_OneBlockPoints_proof_635331ed52de
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81
import Theorems.hex_c9.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedRegularisation_proof_73a4e2c90db9
import Theorems.hex_ce.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_Regular_ChartComparison_proof_cb37c5d74969
import Theorems.hex_18.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Regular_ChartMollifiedBounds_proof_26ceefebb180
import Theorems.hex_90.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Regular_CutoffsExist_proof_f4ff773d4377
import Theorems.hex_c1.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Regular_ExpQuadMonomial_proof_22b86a7bc476
import Theorems.hex_f5.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Regular_GlueRegularised_proof_be8bfe7e35e8
import Theorems.hex_33.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Regular_HodgeDerivative_proof_27abaefb27c3
import Theorems.hex_f7.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_Regular_ImTauBounds_proof_397d8edaeedc
import Theorems.hex_6a.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Regular_KernelPositive_proof_687b7bbd009c
import Theorems.hex_e7.hex_98.Thm_P2M_GroundTheory_Heights__Heights_Regular_LogLogRegularisation_proof_3bd5ae614b76
import Theorems.hex_ae.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Regular_MollifiedLowerBound_proof_5068d8d26e40
import Theorems.hex_13.hex_03.Thm_P2M_GroundTheory_Heights__Heights_Regular_PolyMaxLowerBound_proof_6d4135254189
import Theorems.hex_66.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_Regular_PolyMaxOscillation_proof_a78a3cff7a91
import Theorems.hex_e6.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Regular_RiemannExtensionSlices_proof_5560ddb795d4
import Theorems.hex_19.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_Regular_Tau0Holomorphic_proof_f5a6b6c21e9e
import Theorems.hex_20.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_Regular_TruncPsh_proof_d6e40ba6d28d
import Theorems.hex_f7.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_Regular_TruncTransfer_proof_7e8a7e57ed7a
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.VbLimit
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
  GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree.MuRegSmooth GroundTheory.Heights₂.Heights.LowerBoundFree.TopNPoly
  GroundTheory.Heights₂.Heights.LowerBoundFree.NbarSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
namespace GlobalTheory.CompanionTheory.Ar.Giv.VbLimit
theorem _root_.solution (X : ComponentSetting D O Lt) (B p q : ℕ) (hq : 1 ≤ q) (t : ℝ) {z : (Σ k, ι k) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal D.y)) :
    (q : ℝ)⁻¹ * Real.log ((X.NbarQ B p q t).h z) =
      Real.log (X.S.ref.h z) + X.S.regWeight t (X.M.proj z) +
        ∑ p' ∈ D.SB B, Real.log (D.vertFactor p' z) + (p : ℝ) / q * Real.log (D.A'.h z) := by
  have hVS := VertFactorSmooth.proof VertFactorPos.proof
  set Pd := mCoordIdeal D.y with hPdef
  set a : K → ℤ := (q : ℤ) • muTwDeg X.H B + (p : ℤ) • D.a' with ha
  set F : ((Σ k, ι k) → ℂ) → ℝ := fun z => (X.S.ref.h z * Real.exp (X.S.regWeight t (X.M.proj z))) ^ q *
    (∏ p' ∈ D.SB B, D.vertFactor p' z) ^ q * D.A'.h z ^ p with hFdef
  have hSB : ∀ p' ∈ D.SB B, p' ∈ D.S := fun p' hp' => (Finset.mem_filter.1 hp').1
  have hMH : IsMultiHomogIdeal Pd := D.arith.2.1.2.1
  have hvpos : ∀ z ∈ mcPts Pd, ∀ p' ∈ D.SB B, 0 < D.vertFactor p' z := fun z hz p' hp' =>
    VertFactorPos.proof II Ψ K ι Ω E D p' (hSB p' hp') z hz
  have hpos : ∀ z ∈ mcPts Pd, 0 < F z := by
    intro z hz
    have h2 : 0 < ∏ p' ∈ D.SB B, D.vertFactor p' z := Finset.prod_pos (hvpos z hz)
    exact mul_pos (mul_pos (pow_pos (mul_pos (X.S.ref.pos z hz.1) (Real.exp_pos _)) q) (pow_pos h2 q))
      (pow_pos (D.A'.pos z hz.1) p)
  have hhom : ∀ z ∈ mcPts Pd, ∀ c : K → ℂ, (∀ k, c k ≠ 0) →
      F (torusSmul c z) = (∏ k, ‖c k‖ ^ a k) * F z := by
    intro z hz c hc
    have hcz : torusSmul c z ∈ mcPts Pd := mcPts_smul hMH c hc hz
    have hproj : X.M.proj (torusSmul c z) = X.M.proj z := ((X.M.fibre z hz _ hcz).2 ⟨c, hc, rfl⟩).symm
    have href : X.S.ref.h (torusSmul c z) = (∏ k, ‖c k‖ ^ X.H.aMu k) * X.S.ref.h z := by
      have := X.S.ref.smul c z hc
      rw [X.S.ref_deg] at this
      exact this
    have hA : D.A'.h (torusSmul c z) = (∏ k, ‖c k‖ ^ D.a' k) * D.A'.h z := by
      have := D.A'.smul c z hc
      rw [D.A'_deg] at this
      exact this
    have hV : ∀ p' ∈ D.SB B, D.vertFactor p' (torusSmul c z) =
        (∏ k, ‖c k‖ ^ D.vdeg p' k) * D.vertFactor p' z :=
      fun p' hp' => (hVS II Ψ K ι Ω E D p' (hSB p' hp')).1 z hz c hc
    have hk : ∀ k, ‖c k‖ ^ a k = (‖c k‖ ^ (muTwDeg X.H B) k) ^ q * (‖c k‖ ^ D.a' k) ^ p := by
      intro k
      have hx : ‖c k‖ ≠ 0 := norm_ne_zero_iff.mpr (hc k)
      have hak : a k = (q : ℤ) * (muTwDeg X.H B) k + (p : ℤ) * D.a' k := by
        simp only [ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hak, zpow_add₀ hx, zpow_mul', zpow_natCast, zpow_mul', zpow_natCast]
    have hprod : (∏ k, ‖c k‖ ^ a k) = ((∏ k, ‖c k‖ ^ X.H.aMu k) *
        ∏ p' ∈ D.SB B, ∏ k, ‖c k‖ ^ D.vdeg p' k) ^ q * (∏ k, ‖c k‖ ^ D.a' k) ^ p := by
      rw [Finset.prod_congr rfl fun k _ => hk k, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow,
        muTwDeg, prod_norm_zpow_add_sum hc]
    simp only [hFdef]
    rw [hproj, href, hA, Finset.prod_congr rfl hV, Finset.prod_mul_distrib, hprod]
    ring
  have hN : (X.NbarQ B p q t).h z = F z :=
    (smoothRep_h _ hz).trans (hermOfFun_h_of_mem hMH hhom hz (hpos z hz))
  have hq0 : (q : ℝ) ≠ 0 := by
    have : 0 < q := hq
    positivity
  have href := X.S.ref.pos z hz.1
  have hA := D.A'.pos z hz.1
  have hv0 : ∏ p' ∈ D.SB B, D.vertFactor p' z ≠ 0 := (Finset.prod_pos (hvpos z hz)).ne'
  have hX : (X.S.ref.h z * Real.exp (X.S.regWeight t (X.M.proj z))) ^ q ≠ 0 :=
    (pow_pos (mul_pos href (Real.exp_pos _)) q).ne'
  have hY : (∏ p' ∈ D.SB B, D.vertFactor p' z) ^ q ≠ 0 := pow_ne_zero _ hv0
  have hZ : D.A'.h z ^ p ≠ 0 := (pow_pos hA p).ne'
  rw [hN]
  simp only [hFdef]
  rw [Real.log_mul (mul_ne_zero hX hY) hZ, Real.log_mul hX hY, Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul href.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_prod (fun p' hp' => (hvpos z hz p' hp').ne')]
  field_simp
end GlobalTheory.CompanionTheory.Ar.Giv.VbLimit
