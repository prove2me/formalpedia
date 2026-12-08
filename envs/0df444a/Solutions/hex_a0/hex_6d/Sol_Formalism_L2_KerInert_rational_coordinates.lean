-- Prove2me | solution 1 for Formalism.L2.KerInert.rational_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T17:07:23.350632+00:00
-- url     : https://prove2.me/submissions/415c4e2d-b375-48b1-8c94-dbc1ceb82a53

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_80.hex_22.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_KappaSelfDualFourthPowerLattice
import Definitions.hex_c6.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_CurveIdealPrimeReduction
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_19.hex_61.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgGr
import Definitions.hex_e4.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ReBase
import Definitions.hex_6f.hex_63.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_FinalFree
import Definitions.hex_85.hex_3f.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_MemLatticeFourfoldOfMemDualLattice
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_85.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstUniqueOf
import Definitions.hex_49.hex_ec.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BlockFourfoldHOneEqHOne
import Theorems.hex_df.hex_1e.Thm_Formalism_L2_KerInert_FrRat_lamOf_mem
import Theorems.hex_fa.hex_dd.Thm_Formalism_L2_KerInert_FrRat_lamMM_mem
import Theorems.hex_50.hex_d0.Thm_Formalism_L2_KerInert_FrRat_order_ideal_mem_one_by_one
import Theorems.hex_f0.hex_31.Thm_Formalism_L2_KerInert_FrRat_blockFourfold_hOne_eq_hOne
import Theorems.hex_49.hex_fd.Thm_Formalism_L2_KerInert_FrRat_matH_hOne
import Theorems.hex_18.hex_89.Thm_P2M_Formalism_L2_KerInert_FrRat_stdH_apply__a2610aab0984
import Theorems.hex_cf.hex_68.Thm_Formalism_L2_KerInert_FrRat_ne_zero_of_coprime
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_1f.hex_48.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_emb_conj
import Theorems.hex_d1.hex_6b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_embT_K
import Theorems.hex_ea.hex_ca.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_emb_conj
import Theorems.hex_94.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_sum_tau_trace
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_70.hex_6f.Thm_Formalism_L2_KerInert_IntegralOrthonormalChange_embT_K
import Theorems.hex_17.hex_52.Thm_Formalism_L2_KerInert_IntegralOrthonormalChange_hYY_comb
import Theorems.hex_9d.hex_04.Thm_Formalism_L2_KerInert_Kap_kap_selfDual_lamM
import Theorems.hex_8c.hex_93.Thm_Formalism_L2_KerInert_curve_ideal_prime
import Theorems.hex_d8.hex_8d.Thm_Formalism_L2_Ker_blockFourfold_hOne_eq_hOne
import Theorems.hex_7d.hex_a5.Thm_Formalism_L2_Ker_matH_hOne
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_0a.hex_47.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_33.hex_62.Thm_Formalism_L2_Th1_E_TransW_Sim_mul
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_b2.hex_3e.Thm_Formalism_L2_Th1_F_CmBy_ne_zero
import Theorems.hex_a2.hex_3b.Thm_Formalism_L2_Th1_F_PeriodAreaSignLemmas_area_pos
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_80.hex_95.Thm_Formalism_L2_Th1_F_Universal_IsU_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_4f.hex_3e.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_idx_smul_symm_mem
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_f2.hex_dd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_algebraMap_mkO
import Theorems.hex_1d.hex_a8.Thm_PI_KerTens_W_matH_hOne
import Theorems.hex_c0.hex_ce.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_smulHom_apply
import Theorems.hex_d9.hex_d0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_mul
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_24.hex_e0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_trans
import Theorems.hex_51.hex_a4.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_mul
import Theorems.hex_eb.hex_9c.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_mul
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_e0.hex_5f.Thm_ReciprocityTheory_ChartRestriction_L1_LeadAt_mul
import Theorems.hex_0f.hex_9e.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_mul
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
attribute [local simp] PI.GoodTwo.AlgebraicValuationTrichotomy.algebraMap_mkO
attribute [local simp] PI.UnitaryGroupMassFormula.UnimodLocStd.smulHom_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.MainNotions Formalism.L2.Ker
open Formalism.L2.Th1.H (matH stdH stdLat pow4 imgLat relIdx blk4 IsIsom slice)
open FrRat
namespace Formalism.L2.KerInert
theorem _root_.solution : RatCoord := by
  intro D cc δ B hcc hδ p _ h5 hj g₁ hI hN hM b hb
  have hp : p.Prime := Fact.out
  obtain ⟨cc', δ', hcc', hδ', hcop, hlat⟩ := curve_ideal_prime D cc δ hcc hδ p hj
  set N := relIdx (stdLat B.L (Fin 4 × D.what₂.Tau))
    (imgLat (g₁ : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (pow4 B.lamM)) with hNdef
  have hNc : Nat.Coprime N p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hN)
  set A : ℕ := Ideal.absNorm cc' with hAdef
  have hAmem : ((A : ℕ) : 𝓞 D.host.K) ∈ cc' := Ideal.absNorm_mem cc'
  have hL : B.L.lattice.toAddSubgroup = TaylorLogMetric.lamOf D cc' δ' := B.lat.trans hlat
  have hωmem : δ' * (A : ℂ) ∈ B.L.lattice := by
    have h : δ' * (A : ℂ) ∈ TaylorLogMetric.lamOf D cc' δ' :=
      AddSubgroup.subset_closure ⟨((A : ℕ) : 𝓞 D.host.K), hAmem, by simp⟩
    rw [← hL] at h
    exact h
  have hδ0 : δ' ≠ 0 := by
    rintro rfl
    have hω1 : B.L.ω₁ ∈ TaylorLogMetric.lamOf D cc' 0 := by
      rw [← hL]; exact B.L.ω₁_mem_lattice
    obtain ⟨c, -, hc⟩ := lamOf_mem D cc' 0 _ hω1
    have hω0 : B.L.ω₁ ≠ 0 := by simpa using B.L.indep.ne_zero 0
    exact hω0 (by rw [hc]; ring)
  have hNA0 : N * A ≠ 0 := ne_zero_of_coprime hp (Nat.Coprime.mul hNc hcop)
  have hlamM : B.lamM = lamMM D (TaylorLogMetric.lamOf D cc' δ') := by
    show lamMM D (TaylorLogMetric.lamOf D cc δ) = _
    rw [hlat]

  have hkey : ∀ (w : Fin 4 × D.what₂.Tau) (i' : Fin 4), ∃ a ∈ (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E),
      ∀ τ, g₁.symm (Pi.single w 1) (i', τ) = TaylorLogMetric.embT D τ (a / ((N * A : ℕ) : D.host.E)) := by
    intro w i'
    have hz : (δ' * (A : ℂ)) • (Pi.single w 1 : Fin 4 × D.what₂.Tau → ℂ) ∈ stdLat B.L (Fin 4 × D.what₂.Tau) := by
      intro x _
      by_cases hx : x = w
      · subst hx; simpa using hωmem
      · simp [hx]
    have hm := Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.idx_smul_symm_mem B.L (hOne B.L D.what₂.Tau) B.lamM
      (Kap.kap_selfDual_lamM B hcc hδ) g₁ hI hz
    have hs : slice i' (g₁.symm (N • (δ' * (A : ℂ)) • (Pi.single w 1 : Fin 4 × D.what₂.Tau → ℂ)))
        ∈ lamMM D (TaylorLogMetric.lamOf D cc' δ') := by
      rw [← hlamM]; exact hm i'
    obtain ⟨a, ha, hae⟩ := lamMM_mem D cc' δ' _ hs
    refine ⟨a, ha, fun τ => ?_⟩
    have h1 := congrFun hae τ
    have e : g₁.symm (N • (δ' * (A : ℂ)) • (Pi.single w 1 : Fin 4 × D.what₂.Tau → ℂ)) =
        ((N : ℂ) * (δ' * (A : ℂ))) • g₁.symm (Pi.single w 1) := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, map_smul]
    rw [e] at h1
    simp only [slice, Pi.smul_apply, smul_eq_mul] at h1
    rw [map_div₀, map_natCast, eq_div_iff (by exact_mod_cast hNA0)]
    apply mul_left_cancel₀ hδ0
    push_cast
    linear_combination h1
  choose a ha hau using hkey
  have hY : ∀ (w : Fin 4 × D.what₂.Tau) (i' : Fin 4), ∃ s : ℕ, Nat.Coprime s p ∧
      ∃ d : Fin (Fintype.card D.what₂.Tau) → 𝓞 D.host.K,
      (s : D.host.E) • (fun _ _ => a w i' : Matrix (Fin 1) (Fin 1) D.host.E) =
        ∑ m, (((d m : D.host.K) : D.host.E)) • b m :=
    fun w i' => hb.2.2 _ (order_ideal_mem_one_by_one D (ha w i'))
  choose s hs d hd using hY
  set c : Fin 4 × D.what₂.Tau → Fin 4 → Fin (Fintype.card D.what₂.Tau) → D.host.K :=
    fun w i' m => (d w i' m : D.host.K) / ((s w i' * N * A : ℕ) : D.host.K) with hcdef
  have hS : ∀ w i', Nat.Coprime (s w i' * N * A) p := fun w i' =>
    Nat.Coprime.mul (Nat.Coprime.mul (hs w i') hNc) hcop

  have hX : ∀ w i', ∑ m, ((c w i' m : D.host.K) : D.host.E) * b m 0 0 = a w i' / ((N * A : ℕ) : D.host.E) := by
    intro w i'
    have h00 := congrFun (congrFun (hd w i') 0) 0
    simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Matrix.sum_apply] at h00
    have hs0 : ((s w i' : ℕ) : D.host.E) ≠ 0 := by exact_mod_cast ne_zero_of_coprime hp (hs w i')
    have hNA : ((N * A : ℕ) : D.host.E) ≠ 0 := by exact_mod_cast hNA0
    simp only [hcdef]
    push_cast
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, ← h00]
    push_cast
    field_simp
  have hc1 : ∀ w i' τ, g₁.symm (Pi.single w 1) (i', τ) =
      ∑ m, D.host.φ₀ ((c w i' m : D.host.K) : D.host.E) * TaylorLogMetric.embT D τ (b m 0 0) := by
    intro w i' τ
    rw [hau w i' τ, ← hX w i', map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, IntegralOrthonormalChange.embT_K D τ _ (SetLike.coe_mem _)]
  refine ⟨c, hc1, ?_, ?_⟩
  · intro w i' m
    refine ⟨s w i' * N * A, hS w i', ?_⟩
    have hS0 : ((s w i' * N * A : ℕ) : D.host.K) ≠ 0 := by exact_mod_cast ne_zero_of_coprime hp (hS w i')
    simp only [hcdef]
    rw [mul_div_cancel₀ _ hS0]
    exact RingOfIntegers.isIntegral_coe _
  · intro w w'
    have hH : ∑ x, g₁.symm (Pi.single w 1) x * conj (g₁.symm (Pi.single w' 1) x) = if w = w' then 1 else 0 := by
      have h := hI (g₁.symm (Pi.single w 1)) (g₁.symm (Pi.single w' 1))
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
      rw [FrRat.blockFourfold_hOne_eq_hOne, FrRat.matH_hOne] at h
      rw [FrRat.stdH_apply', FrRat.stdH_apply'] at h
      have ha : ((Formalism.L2.Th1.F.area B.L : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Formalism.L2.Th1.F.PeriodAreaSignLemmas.area_pos B.L).ne'
      have e2 : ∑ x, g₁.symm (Pi.single w 1) x * conj (g₁.symm (Pi.single w' 1) x) =
          ((Formalism.L2.Th1.F.area B.L : ℝ) : ℂ) * ∑ x, g₁.symm (Pi.single w 1) x *
            ((Formalism.L2.Th1.F.area B.L : ℝ) : ℂ)⁻¹ * conj (g₁.symm (Pi.single w' 1) x) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; field_simp
      rw [e2, ← h, Finset.sum_eq_single w (fun i _ hi => by simp [Pi.single_apply, hi]) (by simp)]
      by_cases hw : w = w'
      · subst hw; simp [ha]
      · simp [hw, Pi.single_apply, Ne.symm hw]
    have hemb : ∀ w i' τ, TaylorLogMetric.embT D τ (∑ m, ((c w i' m : D.host.K) : D.host.E) * b m 0 0) =
        g₁.symm (Pi.single w 1) (i', τ) := by
      intro w i' τ
      rw [hc1, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, IntegralOrthonormalChange.embT_K D τ _ (SetLike.coe_mem _)]
    have hG : ∀ i', D.host.φ₀ (∑ m, ∑ n, ((c w i' m : D.host.K) : D.host.E) *
        ((TaylorLogMetric.hYY D (b m) (b n) : D.host.K) : D.host.E) * D.host.conj ((c w' i' n : D.host.K) : D.host.E)) =
        ∑ τ, g₁.symm (Pi.single w 1) (i', τ) * conj (g₁.symm (Pi.single w' 1) (i', τ)) := by
      intro i'
      have hcomb := IntegralOrthonormalChange.hYY_comb D b (fun m => ((c w i' m : D.host.K) : D.host.E))
        (fun m => ((c w' i' m : D.host.K) : D.host.E)) (fun m => SetLike.coe_mem _) (fun m => SetLike.coe_mem _)
      have e3 : ∑ m, ∑ n, ((c w i' m : D.host.K) : D.host.E) * ((TaylorLogMetric.hYY D (b m) (b n) : D.host.K) : D.host.E) *
          D.host.conj ((c w' i' n : D.host.K) : D.host.E) =
          ((TaylorLogMetric.hYY D (∑ m, ((c w i' m : D.host.K) : D.host.E) • b m)
            (∑ m, ((c w' i' m : D.host.K) : D.host.E) • b m) : D.host.K) : D.host.E) := by
        rw [hcomb]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        ring
      rw [e3]
      unfold TaylorLogMetric.hYY
      rw [← Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL.sum_tau_trace]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [Fin.sum_univ_one, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [map_mul, Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL.emb_conj, hemb, hemb]
    have e4 := hH
    rw [Fintype.sum_prod_type] at e4
    apply D.host.φ₀.injective
    rw [map_sum, Finset.sum_congr rfl (fun i' _ => hG i'), e4]
    split_ifs <;> simp
end Formalism.L2.KerInert
