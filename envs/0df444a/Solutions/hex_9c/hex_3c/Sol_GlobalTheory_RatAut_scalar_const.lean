-- Prove2me | solution 1 for GlobalTheory.RatAut.scalar_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:44:56.638496+00:00
-- url     : https://prove2.me/submissions/0255d828-040a-4a3e-a1a0-fe93987c8a8a

import Mathlib
import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDetSmulSubOne
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussSumNondegenerateFiniteHermitianModuleStatement
import Definitions.hex_fc.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexMapNsmulComapEqAbsNormDetStatement
import Definitions.hex_e1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLatticeSelfDualFgFullIndexStatement
import Definitions.hex_41.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGaussianRealIsometryNoFixedStatement
import Definitions.hex_30.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormulaStatement
import Definitions.hex_aa.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionCommQuasiReflectionStatement
import Definitions.hex_c5.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalIsometryVacuumScalarGaussSumIntegralStatement
import Definitions.hex_b6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteWeilRepEqLatticeIntertwinerMulCharacterStatement
import Definitions.hex_4a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSubstitutionThetaHeisenbergUnitaryStatement
import Definitions.hex_3b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaThetaFunctionsOrientedPairStatement
import Definitions.hex_4e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitCharacter
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflections
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryQuasiReflectionLaws
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_d4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionInvariantRationalTarget
import Theorems.hex_b6.hex_89.Thm_GlobalTheory_RatAut_phase_identity
import Theorems.hex_7d.hex_eb.Thm_GlobalTheory_RatAut_exists_phi
import Theorems.hex_97.hex_d3.Thm_GlobalTheory_RatAut_hecke_pow
import Theorems.hex_0c.hex_5d.Thm_GlobalTheory_RatAut_oi_vac
import Theorems.hex_cd.hex_63.Thm_GlobalTheory_RatAut_final_algebra
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_9d.hex_02.Thm_GlobalTheory_CNorm_IsKum_pow_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_d6.hex_2d.Thm_GlobalTheory_FinWeilO_coe_smul
import Theorems.hex_b8.hex_2e.Thm_GlobalTheory_FinWeilO_exists_isLatRep
import Theorems.hex_86.hex_5a.Thm_GlobalTheory_FinWeilO_mt_mul_inv
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_2e.hex_77.Thm_GlobalTheory_FinWeil_exists_goodNorm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_56.hex_cd.Thm_GlobalTheory_HermitianGauss_mem_pts
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_20.hex_81.Thm_GlobalTheory_LatVac_gram_det_isUnit
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_14.hex_10.Thm_GlobalTheory_OrientedHeis_compAt_mul
import Theorems.hex_02.hex_e5.Thm_GlobalTheory_OrientedSmall_mt_mul_inv
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_f0.hex_91.Thm_GlobalTheory_RatAut_IsRat_unitary
import Theorems.hex_de.hex_8b.Thm_GlobalTheory_RatAut_compAt_fin
import Theorems.hex_c9.hex_fd.Thm_GlobalTheory_RatAut_compAt_mul
import Theorems.hex_61.hex_82.Thm_GlobalTheory_RatAut_det_unitary_sub_one
import Theorems.hex_65.hex_f0.Thm_GlobalTheory_RatAut_exists_isHalfIdem
import Theorems.hex_6c.hex_a5.Thm_GlobalTheory_RatAut_finite_data
import Theorems.hex_1c.hex_ce.Thm_GlobalTheory_RatAut_kronecker_unitary
import Theorems.hex_6a.hex_bf.Thm_GlobalTheory_RatAut_map_tau_unitary
import Theorems.hex_6b.hex_87.Thm_GlobalTheory_RatAut_subst_apply
import Theorems.hex_cd.hex_26.Thm_GlobalTheory_RatTrace_phase_identity
import Theorems.hex_0d.hex_dc.Thm_GlobalTheory_RealWeil_compAt_fin
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_7b.hex_c1.Thm_GlobalTheory_T_etaTildeHeckeChar_split_mul_sign_of_norm_formula
import Theorems.hex_e1.hex_a2.Thm_GlobalTheory_T_finiteWeilRep_eq_latticeIntertwiner_mul_character
import Theorems.hex_66.hex_b4.Thm_GlobalTheory_T_integral_gaussian_real_isometry_no_fixed
import Theorems.hex_02.hex_79.Thm_GlobalTheory_T_rationalIsometry_vacuumScalar_gaussSum_integral
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_bb.hex_2e.Thm_GlobalTheory_VacuumO_exists_ne_zero
import Theorems.hex_41.hex_0b.Thm_GlobalTheory_WeilVacMove_compAt_mul
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HermitianGauss.mem_pts
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RatAut
open GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.SplitScalar
variable {D : D7}
open GlobalTheory.SplitDetChar
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
  {η : (AE D)ˣ →* Circle} {of oi : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
  {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
set_option maxHeartbeats 1000000
namespace GlobalTheory.RatAut
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
    (hη : IsEtaTilde D η) (hf : IsFinWeil ψ S T ΛS ΛT (η ^ S.rank) (η ^ T.rank) of) (hi : IsInfWeil ψ θ S T oi)
    (cS : ∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) (cT : ∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) :
    ∃ e s : ℂ, s ≠ 0 ∧ ∀ g h a b, IsRat S g a → IsRat T h⁻¹ b →
      (∀ τ, sS τ * a.map (tauE D τ) = a.map (tauE D τ) * sS τ) → (∀ τ, sT τ * b.map (tauE D τ) = b.map (tauE D τ) * sT τ) →
      (b ⊗ₖ aᵀ - 1).det ≠ 0 → ∀ c : ℂ, c ≠ 0 → IsScalar ψ of oi (g, h) c → ∃ r : ℝ, 0 < r ∧ c * e = r * s := by
  obtain ⟨lam, hlam, hsq⟩ := exists_goodNorm D
  obtain ⟨w, Om, hO⟩ := exists_isLatRep hψ hS hT hlam
  obtain ⟨ε, hε⟩ := exists_isHalfIdem D
  obtain ⟨κ, κ', k1, k2, k3⟩ := exists_phi hη.2.2.1 hε
  obtain ⟨e, he⟩ := GlobalTheory.T.integral_gaussian_real_isometry_no_fixed D S T sS sT cS cT
  refine ⟨e, η (κ ((-1) ^ Fintype.card (Fin T.rank × Fin S.rank))), Circle.coe_ne_zero _,
    fun g h a b ha hb sa sb hd c hc H => ?_⟩
  obtain ⟨d1, d2⟩ := det_unitary_sub_one (P := T.gram ⊗ₖ S.gram⁻¹ᵀ) (by
    rw [Matrix.det_kronecker, Matrix.det_transpose]
    exact mul_ne_zero (pow_ne_zero _ (GlobalTheory.LatVac.gram_det_isUnit T).ne_zero)
      (pow_ne_zero _ (Matrix.isUnit_nonsing_inv_det _ (GlobalTheory.LatVac.gram_det_isUnit S)).ne_zero))
    (kronecker_unitary (GlobalTheory.LatVac.gram_det_isUnit S) ha.unitary hb.unitary)
  have hΔ := left_ne_zero_of_mul_eq_one d1
  obtain ⟨hbij, n, t, c₀, N, M, hn, hc₀, hN, t1, t2, g1, g2, i1, i2⟩ := finite_data hψ hS hT hlam hO.hw ha hb hΔ hd
  have hk : ∀ τ, b.map (tauE D τ) ⊗ₖ (a.map (tauE D τ))ᵀ = (tauE D τ).mapMatrix (b ⊗ₖ aᵀ) := fun τ => by
    ext i j
    exact ((tauE D τ).map_mul _ _).symm
  have hk1 : ∀ τ, (b.map (tauE D τ) ⊗ₖ (a.map (tauE D τ))ᵀ).det = tauE D τ (b ⊗ₖ aᵀ).det := fun τ => by
    rw [hk, RingHom.map_det]
  have hk2 : ∀ τ, (b.map (tauE D τ) ⊗ₖ (a.map (tauE D τ))ᵀ - 1).det = tauE D τ (b ⊗ₖ aᵀ - 1).det := fun τ => by
    rw [hk, RingHom.map_det, map_sub, map_one]
  have hb' : ∀ τ, b.map (tauE D τ) * compAt θ τ (Formalism.L2.Theta.mt T h) = 1 := fun τ => by
    rw [← hb.compAt hθ, ← compAt_mul, inv_mul_cancel, compAt_fin θ τ (one_mem _)]
  obtain ⟨hI, r₂, p₂, h2⟩ := he (fun τ => a.map (tauE D τ)) (fun τ => compAt θ τ (Formalism.L2.Theta.mt S g⁻¹))
    (fun τ => b.map (tauE D τ)) (fun τ => compAt θ τ (Formalism.L2.Theta.mt T h)) fun τ =>
    ⟨by rw [← ha.compAt hθ, ← compAt_mul, mul_inv_cancel, compAt_fin θ τ (one_mem _)], hb' τ,
      map_tau_unitary ha.unitary τ, map_tau_unitary hb.unitary τ, sa τ, sb τ,
      by rw [hk2]; exact (map_ne_zero _).2 hd⟩
  simp only [hk1, hk2, Finset.prod_mul_distrib] at h2
  have hv := oi_vac hi cS cT g h (fun τ => by rw [ha.compAt hθ]; exact sa τ) fun τ => by
    have e1 := mul_eq_one_comm.1 (hb' τ)
    calc _ = compAt θ τ (Formalism.L2.Theta.mt T h) * (b.map (tauE D τ) * sT τ) * compAt θ τ (Formalism.L2.Theta.mt T h) := by
          rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
      _ = _ := by rw [← sb, Matrix.mul_assoc, Matrix.mul_assoc, hb', Matrix.mul_one]
  set δ := ∏ τ, detPlus (sS τ) (sT τ) (compAt θ τ (Formalism.L2.Theta.mt S g⁻¹)) (compAt θ τ (Formalism.L2.Theta.mt T h)) with hδ
  have hδ0 : δ ≠ 0 := fun h0 => by
    obtain ⟨f, f0, hf⟩ := GlobalTheory.VacuumO.exists_ne_zero ψ θ hψ hθ S T sS sT cS cT ΛS ΛT hS hT
    have h1 := hf 1
    simp only [one_mul] at h1
    have h3 := hv f h1.1 h1.2.2
    rw [h0, zero_smul] at h3
    apply f0
    have h4 : oi ((g, h)⁻¹ * (g, h)) f = 0 := by rw [map_mul, Module.End.mul_apply, h3, map_zero]
    rwa [inv_mul_cancel, map_one] at h4
  have da : a.det ≠ 0 := left_ne_zero_of_mul_eq_one
    (det_unitary_sub_one (GlobalTheory.LatVac.gram_det_isUnit S).ne_zero ha.unitary).1
  have db : b.det ≠ 0 := left_ne_zero_of_mul_eq_one
    (det_unitary_sub_one (GlobalTheory.LatVac.gram_det_isUnit T).ne_zero hb.unitary).1
  have hof := GlobalTheory.T.finiteWeilRep_eq_latticeIntertwiner_mul_character D ψ hψ S T ΛS ΛT hS hT _ _ _ _ (hecke_pow hη _).1 (hecke_pow hη _).1 (hecke_pow hη _).2
    (hecke_pow hη _).2 of hf lam hlam hsq w Om hO ε hε g h (κ (Units.mk0 _ da)) (κ (Units.mk0 _ db)⁻¹)
    (by rw [k1, show Formalism.L2.Theta.mt S g = _ from ha, Units.val_mk0, RingHom.map_det]; rfl)
    (by
      have e1 := congrArg Matrix.det (mt_mul_inv T h)
      rw [Matrix.det_mul, Matrix.det_one, show Formalism.L2.Theta.mt T h⁻¹ = _ from hb, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at e1
      rw [k1, Units.val_inv_eq_inv_val, Units.val_mk0]
      congr 2
      rw [← one_mul (incA D _), ← e1, mul_assoc, ← RingHom.map_mul, mul_inv_cancel₀ db, RingHom.map_one, mul_one])
  set z := ((η ^ T.rank) (κ (Units.mk0 _ da)))⁻¹ * (η ^ S.rank) (κ (Units.mk0 _ db)⁻¹) with hz
  obtain ⟨r₁, p₁, h1⟩ := GlobalTheory.T.rationalIsometry_vacuumScalar_gaussSum_integral D ψ hψ θ hθ S T sS sT cS cT ΛS ΛT hS hT w hO.hw g h a b ha hb hbij hI
    (c⁻¹ * δ * z * (lam (idx (latF S T ΛS ΛT) ((latF S T ΛS ΛT).map (rhoF S T (g, h)))))⁻¹)
    (fun f f1 f2 x => by
      have e1 := congrFun (H f f.2) x
      rw [hv f f.2 f2, map_smul, hof, hO.vac _ f f1, normOp, Submodule.coe_smul] at e1
      simp only [Pi.smul_apply, smul_eq_mul, subst_apply] at e1
      rw [← one_mul (f.1 _), ← inv_mul_cancel₀ hc, mul_assoc, ← e1]
      ring) n t t1 t2
  rw [g1] at h1
  have hN' : (N : D.host.E) ^ M ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hN)
  obtain ⟨r₃, p₃, h3⟩ := GlobalTheory.T.etaTildeHeckeChar_split_mul_sign_of_norm_formula D η hη lam hlam hsq ε hε _ _ (mul_ne_zero hN' hd) i1
    (κ' (Units.mk0 _ hN' * Units.mk0 _ hd)) (k2 _)
  obtain ⟨r₄, p₄, h4⟩ := GlobalTheory.T.etaTildeHeckeChar_split_mul_sign_of_norm_formula D η hη lam hlam hsq ε hε _ _ (mul_ne_zero hN' hΔ) i2
    (κ' (Units.mk0 _ hN' * Units.mk0 _ hΔ)) (k2 _)
  simp only [map_mul (tauE D _), map_mul lam, Finset.prod_mul_distrib] at h3 h4
  refine final_algebra p₁ p₂ p₃ p₄ hn hc hδ0 (Circle.coe_ne_zero z) h1 h2 h3 h4 g2 ?_
  rw [← Circle.coe_mul, ← Circle.coe_mul]
  congr 1
  have u0 : Units.mk0 _ hΔ = Units.mk0 _ db ^ S.rank * Units.mk0 _ da ^ T.rank := Units.ext (by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0, Units.val_mk0,
      Matrix.det_kronecker, Matrix.det_transpose, Fintype.card_fin, Fintype.card_fin])
  have u1 : Units.mk0 _ hΔ * star (Units.mk0 _ hΔ) = 1 := Units.ext d1
  have u2 : Units.mk0 _ hΔ * star (Units.mk0 _ hd) = (-1) ^ Fintype.card (Fin T.rank × Fin S.rank) * Units.mk0 _ hd :=
    Units.ext (by simpa using d2)
  have v0 : z * η (κ (Units.mk0 _ hΔ)) = 1 := by
    rw [hz, u0]
    simp only [MonoidHom.pow_apply, map_mul, map_pow, map_inv]
    group
  exact phase_identity (η.comp κ) (η.comp κ') star k3 v0 u1 u2
end GlobalTheory.RatAut
