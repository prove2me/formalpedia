-- Prove2me | solution 2 for GlobalTheory.SplitHecke.hecke_identity_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:42:11.30775+00:00
-- url     : https://prove2.me/submissions/da8b16f3-1bae-4112-8715-9f0d998ac5b5

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_ff.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolutionStatement
import Definitions.hex_ea.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotentStatement
import Definitions.hex_96.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCardStatement
import Definitions.hex_9e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletionStatement
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChartStatement
import Definitions.hex_6d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplitStatement
import Definitions.hex_c0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponentStatement
import Definitions.hex_06.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeElementComponentMemStandardDoubleCosetStatement
import Definitions.hex_e4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankReductionRangeAddCorankStatement
import Definitions.hex_e1.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardCosetsEqSubspacesKernelResidueStatement
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCardMatricesMulEqZeroStatement
import Definitions.hex_b1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardSubspacesKerTransposeEqCardRangeStatement
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Theorems.hex_db.hex_a9.Thm_GlobalTheory_SplitHecke_Hk_mul
import Theorems.hex_fe.hex_5a.Thm_GlobalTheory_SplitHecke_card_inversePrimeReps_integral_right_mul_hecke
import Theorems.hex_fe.hex_a8.Thm_GlobalTheory_SplitHecke_card_tgt
import Theorems.hex_cd.hex_11.Thm_GlobalTheory_SplitHecke_card_heckeCosetReps_integral_right_inversePrime
import Theorems.hex_f8.hex_b2.Thm_GlobalTheory_SplitHecke_count_tgt
import Theorems.hex_ed.hex_97.Thm_GlobalTheory_SplitHecke_nKer_eq_sum
import Theorems.hex_da.hex_13.Thm_GlobalTheory_SplitHecke_one_sub_mul_idem
import Theorems.hex_97.hex_be.Thm_GlobalTheory_SplitHecke_suppAt_one
import Theorems.hex_33.hex_ba.Thm_GlobalTheory_SplitHecke_suppAt_inv
import Theorems.hex_e8.hex_4f.Thm_GlobalTheory_SplitHecke_reps_of
import Theorems.hex_e9.hex_7c.Thm_GlobalTheory_SplitHecke_isDetAt_detU
import Theorems.hex_81.hex_b3.Thm_GlobalTheory_SplitHecke_detU_inv
import Theorems.hex_7e.hex_18.Thm_GlobalTheory_SplitHecke_Chart_map_e
import Theorems.hex_67.hex_4a.Thm_GlobalTheory_SplitHecke_chi_detU
import Theorems.hex_9b.hex_91.Thm_GlobalTheory_SplitHecke_phi_actO
import Theorems.hex_ed.hex_48.Thm_GlobalTheory_SplitHecke_phi_onto
import Theorems.hex_1c.hex_15.Thm_GlobalTheory_SplitHecke_om_pair
import Theorems.hex_43.hex_ed.Thm_GlobalTheory_SplitHecke_sum_ite_eq
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_SplitHecke_sum_combine
import Theorems.hex_2c.hex_86.Thm_GlobalTheory_SplitHecke_const_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_94.hex_fa.Thm_GlobalTheory_SplitHecke_Stab_suppAt_inv
import Theorems.hex_ee.hex_2b.Thm_GlobalTheory_SplitHecke_isHalf_actO
import Theorems.hex_15.hex_4f.Thm_GlobalTheory_SplitHecke_om_eq_sum
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_12.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_zero
import Theorems.hex_41.hex_3a.Thm_GlobalTheory_T_exists_place_chart_of_splitIdempotent
import Theorems.hex_ec.hex_50.Thm_GlobalTheory_T_exists_splitFrame_selfDualLattice_completion
import Theorems.hex_55.hex_86.Thm_GlobalTheory_T_heckeElement_component_mem_standardDoubleCoset
import Theorems.hex_7d.hex_d4.Thm_GlobalTheory_T_mem_homLattice_iff_integralMatrix_splitChart
import Theorems.hex_eb.hex_cb.Thm_GlobalTheory_T_mem_hyperspecial_iff_gInt_of_suppAt_split
import Theorems.hex_df.hex_44.Thm_GlobalTheory_T_splitChart_uniformiser_and_residueCard
import Theorems.hex_89.hex_c2.Thm_GlobalTheory_WeilVacMove_heisO_zero
import Theorems.hex_6c.hex_45.Thm_GlobalTheory_WeilVacMove_isHalf_actO
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_WeilVacMove_mt_one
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
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum Formalism.IndefR.Mult IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitHecke
set_option maxHeartbeats 1000000
open IsLocalRing MeasureTheory
namespace GlobalTheory.SplitHecke
theorem _root_.solution : ∀ {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (Formalism.L2.Theta.AE D)ˣ →* Circle) (om : GA D S × GA D T →* Module.End ℂ (Formalism.IndefR.Datum.WO S T → ℂ)) (P : HeightOneSpectrum (𝓞 D.host.E)) (e : Formalism.L2.Theta.AE D) (ϖ : 𝓞 D.host.E) (x : (Formalism.L2.Theta.AE D)ˣ) (f : Formalism.IndefR.Datum.WO S T → ℂ) (αS : ℕ → GA D S) (αT : ℕ → GA D T) (RS : ℕ → Finset (GA D S)) (RT : ℕ → Finset (GA D T)) (t : ℕ), Formalism.IndefR.Datum.IsWeilDatumO ψ S T χS χT om → IsIdemAt e P → ϖ ∈ P.asIdeal → ϖ ∉ P.asIdeal ^ 2 → (x : Formalism.L2.Theta.AE D) = e * incA D (ϖ : D.host.E) + (1 - e) → (∀ y : (Formalism.L2.Theta.AE D)ˣ, (1 - e) * (y : Formalism.L2.Theta.AE D) = 1 - e → finPart D (e * (y : Formalism.L2.Theta.AE D)) ∈ intAE D → finPart D (e * ((y⁻¹ : (Formalism.L2.Theta.AE D)ˣ) : Formalism.L2.Theta.AE D)) ∈ intAE D → χS y = 1 ∧ χT y = 1) → Formalism.IndefR.Datum.IsThetaFunO ψ S T f → (∀ u ∈ Formalism.IndefR.Datum.latO S T (L0c D S) (L0c D T) (fun _ => True), Formalism.IndefR.Datum.IsHalf e u ∨ Formalism.IndefR.Datum.IsHalf (cA D e) u → Formalism.IndefR.Datum.heisO ψ S T u f = f) → (∀ j, j ≤ S.rank → IsHeckeElt S e (ϖ : D.host.E) j (αS j) ∧ (∀ γ ∈ RS j, SuppAt e S γ) ∧ IsCosetRep S (locPart S (KsphC S ∅) e) (αS j) (RS j)) → (∀ j, j ≤ T.rank → IsHeckeElt T e (ϖ : D.host.E) j (αT j) ∧ (∀ γ ∈ RT j, SuppAt e T γ) ∧ IsCosetRep T (locPart T (KsphC T ∅) e) (αT j)⁻¹ (RT j)) → (∀ k ∈ locPart S (KsphC S ∅) e, ∀ k' ∈ locPart T (KsphC T ∅) e, om (k, k') f = f) ∧ (T.rank = S.rank + t → ∀ k, k ≤ T.rank → ∑ b ∈ RT k, om (1, b) f = ∑ j ∈ Finset.range (min k S.rank + 1), (((Ideal.absNorm P.asIdeal : ℂ)) ^ ((S.rank - j) * (k - j)) * (Formalism.L2.Col.gaussBin (Ideal.absNorm P.asIdeal) t (k - j) : ℂ) * ((χS x : ℂ) * (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ) ^ S.rank)⁻¹ ^ k * ((χT x : ℂ) * (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ) ^ T.rank) ^ j) • ∑ a ∈ RS j, om (a, 1) f) ∧ (S.rank = T.rank + t → ∀ k, k ≤ S.rank → ∑ a ∈ RS k, om (a, 1) f = ∑ j ∈ Finset.range (min k T.rank + 1), (((Ideal.absNorm P.asIdeal : ℂ)) ^ ((T.rank - j) * (k - j)) * (Formalism.L2.Col.gaussBin (Ideal.absNorm P.asIdeal) t (k - j) : ℂ) * ((χT x : ℂ) * (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ) ^ T.rank)⁻¹ ^ k * ((χS x : ℂ) * (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ) ^ S.rank) ^ j) • ∑ b ∈ RT j, om (1, b) f) := by
  intro D ψ S T χS χT om P e ϖ x f αS αT RS RT t hW hP hϖ hϖ2 hx hχ hf hfix hS hT
  classical
  have he := hP.1
  obtain ⟨v, π, hπ⟩ := GlobalTheory.T.exists_place_chart_of_splitIdempotent e he
  obtain ⟨⟨p, hpϖ, hp⟩, hq⟩ := GlobalTheory.T.splitChart_uniformiser_and_residueCard e P v π hP hπ ϖ hϖ hϖ2
  obtain ⟨βS, hβS⟩ := GlobalTheory.T.exists_splitFrame_selfDualLattice_completion e v π he hπ S
  obtain ⟨βT, hβT⟩ := GlobalTheory.T.exists_splitFrame_selfDualLattice_completion e v π he hπ T
  obtain ⟨c, hc, hΛ⟩ := GlobalTheory.T.mem_homLattice_iff_integralMatrix_splitChart e v π he hπ S T βS βT hβS hβT
  have hq0 : Ideal.absNorm P.asIdeal ≠ 0 := fun h => P.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have : Finite (ResidueField (Ov D v)) := Nat.finite_of_card_ne_zero (hq ▸ hq0)
  let _ := Fintype.ofFinite (ResidueField (Ov D v))
  choose U hU1 hU2 using fun w : Matrix (Fin T.rank) (Fin S.rank) (ResidueField (Ov D v)) =>
    phi_onto (βS := βS) (βT := βT) he.1 hπ hc (yw (Fv D.host.F v) p w)
  have hx1 : (1 - e) * (x : AE D) = 1 - e := by
    rw [hx]
    exact one_sub_mul_idem he.1 _
  have hx2 : π x = algebraMap (Ov D v) (Fv D.host.F v) p := by
    rw [hx, π.map_add, π.map_mul, π.map_sub, π.map_one, hπ.map_e he.1, one_mul, sub_self, add_zero, hpϖ]
  have cS := fun {V : HSp D} (β : GL (Fin V.rank) (Fv D.host.F v)) {g : GA D V} {j : ℕ} {u : (Ov D v)ˣ} =>
    chi_detU (g := g) (j := j) (u := u) he.1 hπ β hx1 hx2 fun y h1 h2 h3 => (hχ y h1 h2 h3).1
  have cT := fun {V : HSp D} (β : GL (Fin V.rank) (Fv D.host.F v)) {g : GA D V} {j : ℕ} {u : (Ov D v)ˣ} =>
    chi_detU (g := g) (j := j) (u := u) he.1 hπ β hx1 hx2 fun y h1 h2 h3 => (hχ y h1 h2 h3).2
  have d0 : ∀ {n : ℕ} {a : GL (Fin n) (Fv D.host.F v)}, GInt (Ov D v) a →
      ∃ u : (Ov D v)ˣ, a.1.det = algebraMap (Ov D v) (Fv D.host.F v) (p ^ 0 * u) := fun h => by
    simpa only [pow_zero, one_mul] using h.det
  have d1 : ∀ V : HSp D, detU he.1 V 1 = 1 := fun V => Units.ext (by
    change e * (mt V 1).det + (1 - e) = 1
    rw [GlobalTheory.AdelicLatMove.mt_one, Matrix.det_one, mul_one, add_sub_cancel])
  have src : ∀ j, j ≤ S.rank → ∑ a ∈ RS j, om (a, 1) f =
      ((χT x : ℂ) * (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ) ^ T.rank)⁻¹ ^ j •
        ∑ w, (nKer j w : ℂ) • heisO ψ S T (U w) f := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hS j hj
    have hα := GlobalTheory.T.heckeElement_component_mem_standardDoubleCoset e v π he hπ S βS hβS _ p j _ hpϖ h1
    have hR := reps_of he hπ hβS h1.2.1 h2 h3
    simp only [← card_heckeCosetReps_integral_right_inversePrime hp hj hα hR]
    rw [← sum_ite_eq]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨k₁, k₂, g₁, g₂, h4⟩ := hR.1 a ha
    have hk : Hk (Ov D v) p j (rho S π βS a) := h4 ▸ hα.mul g₁ g₂
    obtain ⟨u, hu⟩ := hk.2.2
    rw [om_pair hW he hf hfix hΛ hp hU1 hU2 (h2 a ha) (suppAt_one T) (fun y => IntM (Ov D v) (y * (rho S π βS a).1))
      (fun y => by rw [MonoidHom.map_one, inv_one, Units.val_one, Matrix.one_mul]) (fun y hy => hy.mul hk.1) (fun y hy => ?_),
      card_inversePrimeReps_integral_right_mul_hecke hp hj hk, hq, splitFacO, d1, χS.map_one, mul_one, cT βS hu, const_eq]
    have := hy.mul hk.2.1
    rwa [Matrix.mul_smul, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one] at this
  have tgt : ∀ j, j ≤ T.rank → ∑ b ∈ RT j, om (1, b) f =
      ((χS x : ℂ) * (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ) ^ S.rank)⁻¹ ^ j •
        ∑ w, (nKer j wᵀ : ℂ) • heisO ψ S T (U w) f := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hT j hj
    have hα := GlobalTheory.T.heckeElement_component_mem_standardDoubleCoset e v π he hπ T βT hβT _ p j _ hpϖ h1
    have hR := reps_of he hπ hβT (suppAt_inv h1.2.1) h2 h3
    rw [MonoidHom.map_inv] at hR
    simp only [← count_tgt hp hj hα hR]
    rw [← sum_ite_eq]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨k₁, k₂, g₁, g₂, h4⟩ := hR.1 b hb
    have hk : Hk (Ov D v) p j (rho T π βT b)⁻¹ := by
      rw [h4, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc]
      exact hα.mul g₂.inv g₁.inv
    obtain ⟨u, hu⟩ := hk.2.2
    have h5 : χS (detU he.1 T b) = (χS x ^ j)⁻¹ := by
      rw [← cS βT (g := b⁻¹) (by rw [MonoidHom.map_inv]; exact hu), detU_inv, χS.map_inv, inv_inv]
    rw [om_pair hW he hf hfix hΛ hp hU1 hU2 (suppAt_one S) (h2 b hb)
      (fun y => IntM (Ov D v) (((rho T π βT b)⁻¹).1 * y))
      (fun y => by rw [MonoidHom.map_one, Units.val_one, Matrix.mul_one]) (fun y hy => hk.1.mul hy) (fun y hy => ?_),
      card_tgt hp hj hk, hq, splitFacO, d1, χT.map_one, inv_one, one_mul, h5, const_eq]
    have := hk.2.1.mul hy
    rwa [Matrix.smul_mul, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] at this
  have hne : ∀ (z : Circle) (m : ℕ), (z : ℂ) * (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ) ^ m ≠ 0 := fun z m =>
    mul_ne_zero z.coe_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2
      (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hq0))).ne'))
  refine ⟨fun k hk k' hk' => ?_, fun hr k hk => ?_, fun hr k hk => ?_⟩
  · have g₁ := (GlobalTheory.T.mem_hyperspecial_iff_gInt_of_suppAt_split e v π he hπ S βS hβS k hk.2).1 hk.1
    have g₂ := (GlobalTheory.T.mem_hyperspecial_iff_gInt_of_suppAt_split e v π he hπ T βT hβT k' hk'.2).1 hk'.1
    have hact : ∀ u, IsHalf e u → (actO S T k⁻¹ k'⁻¹ u ∈ latO S T (L0c D S) (L0c D T) (fun _ => True) ↔
        u ∈ latO S T (L0c D S) (L0c D T) (fun _ => True)) := fun u hu => by
      rw [hΛ _ (isHalf_actO _ _ hu), hΛ _ hu]
      change IntM _ (phi π βS βT c _) ↔ IntM _ (phi π βS βT c _)
      rw [phi_actO]
      refine ⟨fun h => ?_, fun h => (g₂.2.mul h).mul g₁.1⟩
      have := (g₂.1.mul h).mul g₁.2
      rwa [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one,
        ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul] at this
    obtain ⟨u₁, hu₁⟩ := d0 g₁
    obtain ⟨u₂, hu₂⟩ := d0 g₂
    rw [om_eq_sum hW he hf hfix hk.2 hk'.2 (isDetAt_detU he.1 S k) (isDetAt_detU he.1 T k') (R := {0})
      (fun u hu => ?_) (fun u hu hue => ?_) fun u hu hue => (hact u hue).2 hu, splitFacO, cT βS hu₁, cS βT hu₂,
      Finset.sum_singleton, GlobalTheory.SplitScalar.heisO_zero]
    · simp
    · rw [Finset.mem_singleton.1 hu]
      exact ⟨(hact 0 (GlobalTheory.SplitScalar.isHalf_zero e)).2 (zero_mem _), GlobalTheory.SplitScalar.isHalf_zero e⟩
    · exact ⟨0, ⟨Finset.mem_singleton_self _, by rw [sub_zero]; exact (hact u hue).1 hu⟩,
        fun _ h => Finset.mem_singleton.1 h.1⟩
  · rw [tgt k hk, sum_combine _ _ _ (hne (χT x) T.rank) k _ _ (fun j w => nKer j w) _ _ (fun j => ∑ a ∈ RS j, om (a, 1) f)
      (fun j hj => src j (by rw [Finset.mem_range] at hj; omega)) fun w => nKer_eq_sum hr wᵀ]
    simp only [hq, Nat.cast_pow]
  · rw [src k hk, sum_combine _ _ _ (hne (χS x) S.rank) k _ _ (fun j w => nKer j wᵀ) _ _ (fun j => ∑ b ∈ RT j, om (1, b) f)
      (fun j hj => tgt j (by rw [Finset.mem_range] at hj; omega)) fun w => nKer_eq_sum hr w]
    simp only [hq, Nat.cast_pow]
end GlobalTheory.SplitHecke
