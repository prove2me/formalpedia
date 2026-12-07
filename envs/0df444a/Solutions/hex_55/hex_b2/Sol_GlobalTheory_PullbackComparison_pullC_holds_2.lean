-- Prove2me | solution 2 for GlobalTheory.PullbackComparison.pullC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:25:11.881855+00:00
-- url     : https://prove2.me/submissions/235e8e9d-1bd0-4dca-86dd-532920b844c5

import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_2f.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocJEqMeas
import Definitions.hex_7a.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotMeas
import Definitions.hex_b6.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsBij
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_ce.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BaseOfCore
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_28.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EquivPf
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_d4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHaarMeasuresPullbackRealGroup
import Theorems.hex_b3.hex_f3.Thm_GlobalTheory_PullbackComparison_weil_pi
import Theorems.hex_47.hex_82.Thm_GlobalTheory_PullbackComparison_eM_emb
import Theorems.hex_20.hex_51.Thm_GlobalTheory_PullbackComparison_rset_iff
import Theorems.hex_11.hex_d3.Thm_GlobalTheory_PullbackComparison_map_muL
import Theorems.hex_97.hex_eb.Thm_GlobalTheory_PullbackComparison_sf_muL
import Theorems.hex_3e.hex_e6.Thm_GlobalTheory_PullbackComparison_map_nuL
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_PullbackComparison_sf_nuL
import Theorems.hex_bb.hex_e2.Thm_GlobalTheory_PullbackComparison_inv_muL
import Theorems.hex_98.hex_34.Thm_GlobalTheory_PullbackComparison_weil_loc
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_e6.hex_46.Thm_PI_ScPiBuildW_Rv_locFrame_e
import Theorems.hex_1a.hex_0b.Thm_PI_ScPiBuildW_Rv_locFrame_f
import Theorems.hex_ce.hex_54.Thm_PI_ScPiBuildW_Rv_locFrame_w
import Theorems.hex_62.hex_93.Thm_PI_ScPiBuildW_Rv_locFrame_z
import Theorems.hex_68.hex_bd.Thm_PI_UnitaryGroupMassFormula_MeasWCore_Memb_mapV_apply
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_b0.hex_b9.Thm_WlocSk_NB_mk_ee
import Theorems.hex_06.hex_18.Thm_WlocSk_NB_mk_es
import Theorems.hex_79.hex_78.Thm_WlocSk_NB_mk_ew
import Theorems.hex_79.hex_82.Thm_WlocSk_NB_mk_se
import Theorems.hex_44.hex_eb.Thm_WlocSk_NB_mk_ss
import Theorems.hex_f4.hex_d2.Thm_WlocSk_NB_mk_sw
import Theorems.hex_31.hex_34.Thm_WlocSk_NB_mk_we
import Theorems.hex_13.hex_61.Thm_WlocSk_NB_mk_ws
import Theorems.hex_ae.hex_f0.Thm_WlocSk_NB_mk_ww
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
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
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_e
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_f
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_w
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_z
attribute [local simp] PI.UnitaryGroupMassFormula.MeasWCore.Memb.mapV_apply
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
attribute [local simp] WlocSk.NB.mk_ee
attribute [local simp] WlocSk.NB.mk_es
attribute [local simp] WlocSk.NB.mk_ew
attribute [local simp] WlocSk.NB.mk_se
attribute [local simp] WlocSk.NB.mk_ss
attribute [local simp] WlocSk.NB.mk_sw
attribute [local simp] WlocSk.NB.mk_we
attribute [local simp] WlocSk.NB.mk_ws
attribute [local simp] WlocSk.NB.mk_ww



set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf
open GlobalTheory GlobalTheory.PullbackComparison
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PullbackComparison
theorem _root_.solution : GlobalTheory.TypeAsm.PullC := by
  intro D X Y u C t μ ν h
  have hH : ∀ τ, IsHaarOn (Rset D.R.k D.R.rS (GlobalTheory.TypeAsm.gamT C t τ)⁻¹) (μ τ) := fun τ => (h τ).2.1
  have hC : ∀ τ, ν τ {x | Matrix.of x ∉ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS)} = 0 := fun τ => (h τ).2.2.2.1
  have hQ := fun τ => (h τ).2.2.2.2
  haveI : ∀ τ, SigmaFinite (μ τ) := fun τ => (h τ).1
  haveI : ∀ τ, SigmaFinite (ν τ) := fun τ => (h τ).2.2.1
  set μl : ∀ τ : D.what₂.Tau, Measure (Formalism.REAL.UJ (X.B.I.ε (vOf X τ))) := fun τ => (μ τ).comap (eM C τ) with hμl
  set νl' : ∀ τ : D.what₂.Tau, Measure (Formalism.REAL.UJ (X.B.I.ε (vOf X τ))) :=
    fun τ => (ν τ).comap (Formalism.L2.SG.Pf.LocJEq.Smap C τ (t.pt.1 (vOf X τ))) with hνl'
  haveI : ∀ τ, SigmaFinite (μl τ) := fun τ => sf_muL C t τ (hH τ)
  haveI : ∀ τ, SigmaFinite (νl' τ) := fun τ => sf_nuL C t τ (hC τ)
  have hmap : ∀ τ, (μl τ).map (eM C τ) = μ τ := fun τ => map_muL C t τ (hH τ)
  set Rq : (∀ τ : D.what₂.Tau, Formalism.REAL.UJ (X.B.I.ε (vOf X τ))) ≃ᵐ X.B.I.Ginf :=
    MeasurableEquiv.piCongrLeft (fun v => Formalism.REAL.UJ (X.B.I.ε v)) X.pl.symm with hRq
  have hRq_apply : ∀ p τ, Rq p (vOf X τ) = p τ := fun p τ => Equiv.piCongrLeft_apply_apply _ _ _ _
  have hRq_symm : ∀ x τ, Rq.symm x τ = x (vOf X τ) := by
    intro x τ
    have := hRq_apply (Rq.symm x) τ
    rw [Rq.apply_symm_apply] at this
    exact this.symm
  have hRq_mul : ∀ p q, Rq (p * q) = Rq p * Rq q := by
    intro p q
    funext v
    obtain ⟨τ, rfl⟩ := X.pl.symm.surjective v
    show Rq (p * q) (vOf X τ) = Rq p (vOf X τ) * Rq q (vOf X τ)
    rw [hRq_apply, hRq_apply, hRq_apply]
    rfl
  set νl : ∀ v : InfinitePlace X.B.I.F, Measure (Formalism.REAL.UJ (X.B.I.ε v)) :=
    Equiv.piCongrLeft (fun v => Measure (Formalism.REAL.UJ (X.B.I.ε v))) X.pl.symm νl' with hνldef
  have hνl : ∀ τ, νl (vOf X τ) = νl' τ := fun τ => Equiv.piCongrLeft_apply_apply _ _ _ _
  have hsνl : ∀ v, SigmaFinite (νl v) := by
    intro v
    obtain ⟨τ, rfl⟩ := X.pl.symm.surjective v
    have := (inferInstance : SigmaFinite (νl' τ))
    rw [← hνl τ] at this
    exact this
  have hpiν : Measure.pi νl = (Measure.pi νl').map Rq := by
    rw [← (measurePreserving_piCongrLeft νl X.pl.symm).map_eq]
    congr 2
    funext τ
    exact hνl τ
  have hpiG : Formalism.L2.SG.ProjRows.muInf X.B.I =
      (Measure.pi fun τ : D.what₂.Tau => Formalism.REAL.muG (X.B.I.ε (vOf X τ))).map Rq :=
    ((measurePreserving_piCongrLeft (fun v => Formalism.REAL.muG (X.B.I.ε v)) X.pl.symm).map_eq).symm
  set E : (∀ τ : D.what₂.Tau, Formalism.REAL.UJ (X.B.I.ε (vOf X τ))) → D.what₂.Tau → Formalism.QuantumDeterminants.Mt D.R.k D.R.rS :=
    fun p τ => eM C τ (p τ) with hEdef
  have hE : MeasurableEmbedding E := by
    refine MeasurableEmbedding.of_measurable_inverse
      (g := fun y τ => Function.extend (eM C τ) id (fun _ => (1 : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)))) (y τ))
      (measurable_pi_lambda _ fun τ => (eM_emb C τ).measurable.comp (measurable_pi_apply τ)) ?_
      (measurable_pi_lambda _ fun τ =>
        ((eM_emb C τ).measurable_extend measurable_id measurable_const).comp (measurable_pi_apply τ)) ?_
    · have : Set.range E = Set.univ.pi fun τ => Set.range (eM C τ) := by
        ext y
        simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, true_implies]
        constructor
        · rintro ⟨p, rfl⟩ τ
          exact ⟨p τ, rfl⟩
        · intro hy
          choose p hp using hy
          exact ⟨p, funext hp⟩
      rw [this]
      exact MeasurableSet.univ_pi fun τ => (eM_emb C τ).measurableSet_range
    · intro p
      funext τ
      exact (eM_emb C τ).injective.extend_apply id _ (p τ)
  have hpiμ : Measure.pi μ = (Measure.pi μl).map E := by
    haveI : ∀ τ, SigmaFinite ((μl τ).map (eM C τ)) := fun τ => by rw [hmap τ]; infer_instance
    rw [Measure.pi_map_pi (μ := μl) (f := fun τ => eM C τ) (fun τ => (eM_emb C τ).measurable.aemeasurable)]
    congr 1
    funext τ
    exact (hmap τ).symm
  refine ⟨(Measure.pi μl).map Rq, νl, hsνl, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Rq.sigmaFinite_map
  · intro h0
    have h1 : Measure.pi μl = 0 := (Measure.map_eq_zero_iff Rq.measurable.aemeasurable).1 h0
    have h2 : Measure.pi μl Set.univ = 0 := by rw [h1]; rfl
    rw [Measure.pi_univ, Finset.prod_eq_zero_iff] at h2
    obtain ⟨τ, -, hτ⟩ := h2
    rw [Measure.measure_univ_eq_zero] at hτ
    apply (hH τ).2.1
    rw [← hmap τ, hτ, Measure.map_zero]
  · rw [Rq.map_apply]
    refine measure_mono_null (t := ⋃ τ, Function.eval τ ⁻¹'
      {a : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)) | Matrix.of (eM C τ a) ∉ Rset D.R.k D.R.rS (GlobalTheory.TypeAsm.gamT C t τ)⁻¹}) ?_
      (measure_iUnion_null fun τ => Measure.pi_eval_preimage_null _ ?_)
    · intro p hp
      have hp' : Rq p ∉ Formalism.L2.SG.TermOp.Vanish.Rset t := hp
      rw [rset_iff C t] at hp'
      push_neg at hp'
      obtain ⟨τ, hτ⟩ := hp'
      rw [hRq_apply] at hτ
      exact Set.mem_iUnion.2 ⟨τ, hτ⟩
    · show ((μ τ).comap (eM C τ)) _ = 0
      rw [(eM_emb C τ).comap_apply]
      refine measure_mono_null ?_ (hH τ).2.2.1
      rintro _ ⟨a, ha, rfl⟩
      exact ha
  · intro s hs
    have hinvs : ∀ τ, (μl τ).map (fun a => Rq.symm s τ * a) = μl τ := by
      intro τ
      refine inv_muL C t τ (hH τ) _ ?_
      rw [hRq_symm]
      exact (rset_iff C t s).1 hs τ
    haveI : ∀ τ, SigmaFinite ((μl τ).map (fun a => Rq.symm s τ * a)) := fun τ => by rw [hinvs τ]; infer_instance
    have hpm := Measure.pi_map_pi (μ := μl) (f := fun τ a => Rq.symm s τ * a)
      (fun τ => (measurable_const_mul _).aemeasurable)
    have hcomp : (fun x => s * x) ∘ Rq = Rq ∘ (fun (p : ∀ τ : D.what₂.Tau, Formalism.REAL.UJ (X.B.I.ε (vOf X τ)))
        (i : D.what₂.Tau) => Rq.symm s i * p i) := by
      funext p
      show s * Rq p = Rq (Rq.symm s * p)
      rw [hRq_mul, Rq.apply_symm_apply]
    have hmeas : Measurable (fun (p : ∀ τ : D.what₂.Tau, Formalism.REAL.UJ (X.B.I.ε (vOf X τ)))
        (i : D.what₂.Tau) => Rq.symm s i * p i) :=
      measurable_pi_lambda _ fun τ => (measurable_const_mul _).comp (measurable_pi_apply τ)
    rw [Measure.map_map (measurable_const_mul s) Rq.measurable, hcomp,
      ← Measure.map_map Rq.measurable hmeas, hpm]
    congr 2
    funext τ
    exact hinvs τ
  · intro f hf
    rw [hpiG, hpiν, lintegral_map_equiv, lintegral_map_equiv]
    simp_rw [lintegral_map_equiv, ← hRq_mul]
    exact weil_pi (fun τ => Formalism.REAL.muG (X.B.I.ε (vOf X τ))) μl νl'
      (fun τ g hg => weil_loc C t τ (hH τ) (hC τ) (hQ τ) g hg) (fun p => f (Rq p)) (hf.comp Rq.measurable)
  · intro K _
    rw [Rq.map_apply, hpiμ, hE.map_apply]
    congr 1
    ext p
    constructor
    · intro hp
      refine ⟨Rq p, hp, funext fun τ => ?_⟩
      show eM C τ (Rq p (vOf X τ)) = eM C τ (p τ)
      rw [hRq_apply]
    · rintro ⟨x, hx, hxE⟩
      have hpx : p = Rq.symm x := funext fun τ => by
        rw [hRq_symm]
        exact ((eM_emb C τ).injective (congrFun hxE τ)).symm
      show Rq p ∈ K
      rw [hpx, Rq.apply_symm_apply]
      exact hx
  · intro τ
    rw [hνl τ]
    exact map_nuL C t τ (hC τ)
end GlobalTheory.PullbackComparison
