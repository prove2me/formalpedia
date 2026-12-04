-- Prove2me | solution 1 for Formalism.L2.SG.Pf.VolPinAsm.dictC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:20:30.583967+00:00
-- url     : https://prove2.me/submissions/03ae44d1-1d62-4f13-8316-ec58a46d1262

import Mathlib
import Definitions.hex_a5.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolumeDictionaryLuDecomposition
import Definitions.hex_c4.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_PtEntryExists
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_91.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BlkOfOfPtEntry
import Theorems.hex_6c.hex_16.Thm_P2M_Formalism_L2_SG_Pf_VolPinAsm_P_m_eq_c62ba86e359a
import Theorems.hex_bd.hex_09.Thm_Formalism_L2_SG_Pf_VolPinAsm_conjW_up
import Theorems.hex_53.hex_67.Thm_Formalism_L2_SG_Pf_VolPinAsm_conjW_blk
import Theorems.hex_c6.hex_5f.Thm_Formalism_L2_SG_Pf_VolPinAsm_inS_frame
import Theorems.hex_29.hex_86.Thm_Formalism_L2_SG_Pf_VolPinAsm_FMm_mul
import Theorems.hex_f1.hex_29.Thm_Formalism_L2_SG_Pf_VolPinAsm_FMm_inv
import Theorems.hex_61.hex_1c.Thm_Formalism_L2_SG_Pf_VolPinAsm_realFM
import Theorems.hex_a8.hex_91.Thm_Formalism_L2_SG_Pf_VolPinAsm_coef_efr
import Theorems.hex_2a.hex_07.Thm_Formalism_L2_SG_Pf_VolPinAsm_K_FM
import Theorems.hex_fe.hex_a2.Thm_Formalism_L2_SG_Pf_VolPinAsm_Alin_apply
import Theorems.hex_d3.hex_e9.Thm_Formalism_L2_SG_Pf_VolPinAsm_Alin_shear
import Theorems.hex_61.hex_11.Thm_Formalism_L2_SG_Pf_VolPinAsm_upUni_map
import Theorems.hex_a2.hex_60.Thm_Formalism_L2_SG_Pf_VolPinAsm_sgnM_map
import Theorems.hex_82.hex_b5.Thm_Formalism_L2_SG_Pf_VolPinAsm_sgn_conj_apply
import Theorems.hex_af.hex_af.Thm_Formalism_L2_SG_Pf_VolPinAsm_conj_key
import Theorems.hex_8f.hex_6c.Thm_Formalism_L2_SG_Pf_VolPinAsm_conj_off
import Theorems.hex_70.hex_9e.Thm_Formalism_BasicNotions_rdE_pos_le
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_fb.hex_50.Thm_Formalism_GaloisIrreducibility_CycleCommutantPowers_conj_key
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_52.hex_1b.Thm_Formalism_L2_SG_Pf_FibreCounting_frame_apply
import Theorems.hex_07.hex_62.Thm_Formalism_L2_SG_Pf_FibreCounting_frame_eq
import Theorems.hex_e6.hex_8f.Thm_Formalism_L2_SG_Pf_PairValG_gval_eq_G
import Theorems.hex_26.hex_25.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_conj_key
import Theorems.hex_a3.hex_6f.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_gram_gg_unit
import Theorems.hex_8a.hex_63.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_tri_exists
import Theorems.hex_21.hex_a0.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_det
import Theorems.hex_64.hex_80.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_inv
import Theorems.hex_4c.hex_0d.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_mul
import Theorems.hex_ec.hex_77.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_sgn
import Theorems.hex_5f.hex_81.Thm_Formalism_L2_SG_Pf_VolPinAsm_nr_units
import Theorems.hex_2e.hex_7d.Thm_Formalism_L2_SG_Pf_VolPinAsm_volume_dictionary_lu_decomposition
import Theorems.hex_57.hex_1e.Thm_Formalism_L2_SG_Pf_double_coset_equivalence
import Theorems.hex_05.hex_a5.Thm_Formalism_L2_SG_Pf_mem_NLam_map
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_d4.hex_df.Thm_P2M_Formalism_L2_SG_Pf_StabilizerIndexVolumes_tw_frame__afd9ff2e7d58
import Theorems.hex_ec.hex_68.Thm_PI_GGConvScalarW_sgn_conj_apply
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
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
open scoped Classical
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.PairVal Formalism.L2.SG.Pf.StabilizerIndexVolumes
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PackageTie2
namespace Formalism.L2.SG.Pf.VolPinAsm
theorem _root_.solution : DictC := by
  intro D X Y u u' t _ hGt w _ F' L U hN γw s s' _ _ hs' hdec
  obtain ⟨hLu, hZu, hZ1⟩ := nr_units hN
  obtain ⟨hRep, -, hL, hU, -⟩ := hN
  have hT : ((Tu D u : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 (D.mem u).A.T_prime.ne_zero
  have hGv : Gval (lf D (X.Fu u)) F' ≠ 0 := by
    have e := Formalism.L2.SG.Pf.PairValG.gval_eq_G (Y.rowsOK u) hRep
    intro h0; exact hGt (e.symm.trans h0)
  have hGr : IsUnit (gramOf (gg (X.Fu u) F'.fl)).det :=
    gram_gg_unit (X.Fu u) F'.fl (star_natCast _) (star_natCast _) hZu hGv
  obtain ⟨h, hmk⟩ := hRep
  obtain ⟨n0, hn0, m0, hm0, hfr, -⟩ := (Formalism.L2.SG.Pf.double_coset_equivalence _ _ _ _ _).1 hmk.symm
  obtain ⟨-, h2, h3, h4⟩ := volume_dictionary_lu_decomposition Y t hL hU hZu hZ1 hGr hT hn0 hm0 hfr
  refine ⟨(rpt X n0 hn0.1.1).1, Phi X (X.Fu u) F'.fl hL hU hZu hZ1 hGr, h2, h3, h4, ?_⟩

  have hγi : t.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := t.rep.2.2.1
  have hγΛ : Formalism.HermitianLatticesTheory.gmap t.lin t.lam' = t.lam := t.rep.2.2.2.1
  have hγx : RatLink X t.pt t.lin := t.rep.2.1
  have hfe : t.frame = Formalism.L2.SG.Saturated.mapL t.lin hγi (lf D (X.Fu u')) := Formalism.L2.SG.Pf.FibreCounting.frame_eq t
  set m0' := t.lin⁻¹ * m0 * t.lin with hm0'def
  have hm0' : m0' ∈ NLam t.lam' (lf D (X.Fu u')) :=
    (Formalism.L2.SG.Pf.mem_NLam_map t.lin hγi t.lam' (lf D (X.Fu u')) m0).1 (by rw [hγΛ, ← hfe]; exact hm0)
  obtain ⟨Mm, hMmU, hMm⟩ := tri_exists (X.Fu u') m0' hm0'.2.1 hm0'.2.2
  have hMmu : IsUnit Mm.det := by rw [up_det hMmU]; exact isUnit_one
  set g := n0 * m0 * t.lin with hgdef
  have hg : ∀ b, g ((X.Fu u').fvec b) = F'.fl.fvec b := by
    intro b
    have e1 : frame F' b = n0 (m0 (frame t.frame b)) := hfr b
    have e2 : frame t.frame b = t.lin ((X.Fu u').fvec b) := Formalism.L2.SG.Pf.FibreCounting.frame_apply t b
    show n0 (m0 (t.lin ((X.Fu u').fvec b))) = F'.fl.fvec b
    rw [← e2]; exact e1.symm
  have hrd : (0 : ℝ) < D.host.rdE := (Formalism.BasicNotions.rdE_pos_le D).1
  have hrdc : (D.host.rdE : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hrd.ne'
  have hUu : IsUnit U.det := by rw [up_det hU]; exact isUnit_one

  choose S hSU hS using fun v => inS_frame (hs' v)
  have hSu : ∀ v, IsUnit (S v).det := fun v => by rw [up_det (hSU v)]; exact isUnit_one
  set N : InfinitePlace X.B.I.F → Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) ℂ := fun v =>
    sgnM D.R.rS * U.map (phiV X v) * sgnM D.R.rS * (Mm⁻¹).map (phiV X v) * S v with hN
  have hNU : ∀ v, IsUpUni (N v) := fun v =>
    up_mul (up_mul (up_sgn (upUni_map (phiV X v) hU)) (upUni_map (phiV X v) (up_inv hMmU))) (hSU v)
  have hNu : ∀ v, IsUnit (N v).det := fun v => by rw [up_det (hNU v)]; exact isUnit_one
  refine ⟨fun p => (D.host.rdE : ℂ) ^ (p.1.2.1 - p.1.1.1) *
      ((-1) ^ (D.R.rS - p.1.1.1) * (-1) ^ (D.R.rS - p.1.2.1)), fun p => ?_,
    fun v => Alin w (D.host.rdE : ℂ) (N v), fun v x x' p hxx => Alin_shear w _ (hNU v) hrdc x x' p hxx,
    fun β v => ?_⟩
  · rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_pow, mul_one,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hrd.le]
  funext p

  set τ := tw (X.Fu u) F'.fl L (hLu_of hL) hZu hGr ((β⁻¹ : StG w) : GLR D) with hτdef
  set xβ := rpt X τ (tw_isom_st (X.Fu u) F'.fl hL hU hZu hZ1 hGr β⁻¹) with hxβ
  set xn := rpt X n0 hn0.1.1 with hxn
  set ρ := t.lin⁻¹ * (n0⁻¹ * τ * n0) * t.lin with hρ
  set zz := t.pt⁻¹ * (xn⁻¹ * xβ * xn) * t.pt with hzz
  have hzzL : RatLink X zz ρ :=
    Formalism.L2.SG.TermOp.Vanish.ratLink_mul X (Formalism.L2.SG.TermOp.Vanish.ratLink_mul X
      (Formalism.L2.SG.TermOp.Vanish.ratLink_inv X hγx) (Formalism.L2.SG.TermOp.Vanish.ratLink_mul X
        (Formalism.L2.SG.TermOp.Vanish.ratLink_mul X (Formalism.L2.SG.TermOp.Vanish.ratLink_inv X (rpt_spec X _ _))
          (rpt_spec X _ _)) (rpt_spec X _ _))) hγx
  set P := P'm (X.Fu u) F'.fl L (((β⁻¹ : StG w) : GLR D) : MatR D) with hPdef
  have hτF : FM F'.fl.fvec τ P := fun b => tw_frame' (hLu_of hL) hZu hGr _ b
  have hK : FM (X.Fu u').fvec ρ (Mm * P * Mm⁻¹) := by
    have e : ρ = m0' * (g⁻¹ * τ * g) * m0'⁻¹ := by rw [hρ, hm0'def, hgdef]; group
    rw [e]; exact K_FM τ g m0' hg hτF hMm hMmu
  set Xβ : MatR D := (ptMat w)⁻¹ * ((β : GLR D) : MatR D) * ptMat w with hXβ
  have hβS : (β : GLR D) ∈ StSet (ptMat w) := β.2
  obtain ⟨hXup, hXrel⟩ := conjW_up hβS
  have hPeq : P = sgnM D.R.rS * (U⁻¹ * Xβ * U) * sgnM D.R.rS := by
    have hBu : IsUnit ((((β⁻¹ : StG w) : GLR D) : MatR D)).det := Matrix.isUnits_det_units _
    refine P'm_eq hL hU hZu hZ1 hBu ?_
    have e : (((β⁻¹ : StG w) : GLR D) : MatR D) = ((β : GLR D) : MatR D)⁻¹ := by
      rw [Subgroup.coe_inv, Matrix.coe_units_inv]
    rw [e]; exact hXrel

  have hgrp : γw⁻¹ * (s⁻¹ * ((rpt X n0 hn0.1.1).1⁻¹ * Phi X (X.Fu u) F'.fl hL hU hZu hZ1 hGr β *
      (rpt X n0 hn0.1.1).1) * s) * γw = s'⁻¹ * zz.1 * s' := by
    have e1 : zz.1 = t.pt.1⁻¹ * (xn.1⁻¹ * xβ.1 * xn.1) * t.pt.1 := by
      simp only [hzz, Prod.fst_mul, Prod.fst_inv]
    have e2 : γw = s⁻¹ * t.pt.1 * s' := by rw [hdec]; group
    rw [e1, e2]
    show (s⁻¹ * t.pt.1 * s')⁻¹ * (s⁻¹ * (xn.1⁻¹ * xβ.1 * xn.1) * s) * (s⁻¹ * t.pt.1 * s') = _
    group
  have hmi : ∀ a : Formalism.REAL.UJ (X.B.I.ε v), Formalism.MainNotions.S.uMat a * Formalism.MainNotions.S.uMat a⁻¹ = 1 := by
    intro a
    show _ * (((a⁻¹ : Formalism.REAL.UJ (X.B.I.ε v)) : (Matrix (Fin X.B.I.n) (Fin X.B.I.n) ℂ)ˣ) :
      Matrix (Fin X.B.I.n) (Fin X.B.I.n) ℂ) = 1
    rw [Subgroup.coe_inv, Units.mul_inv]
  have hu : Formalism.MainNotions.S.uMat ((s'⁻¹ * zz.1 * s') v) =
      (Formalism.MainNotions.S.uMat (s' v))⁻¹ * Formalism.MainNotions.S.uMat (zz.1 v) * Formalism.MainNotions.S.uMat (s' v) := by
    have hi : Formalism.MainNotions.S.uMat ((s' v)⁻¹) = (Formalism.MainNotions.S.uMat (s' v))⁻¹ :=
      (Matrix.inv_eq_right_inv (hmi (s' v))).symm
    show Formalism.MainNotions.S.uMat ((s' v)⁻¹ * zz.1 v * s' v) = _
    show Formalism.MainNotions.S.uMat ((s' v)⁻¹) * Formalism.MainNotions.S.uMat (zz.1 v) * Formalism.MainNotions.S.uMat (s' v) = _
    rw [hi]
  have hs'u : IsUnit (Formalism.MainNotions.S.uMat (s' v)).det := by
    have := congrArg Matrix.det (hmi (s' v))
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one this)
  have hFM : FM (efr X u' v) (fun y => ((Formalism.MainNotions.S.uMat (s' v))⁻¹ * Formalism.MainNotions.S.uMat (zz.1 v) *
      Formalism.MainNotions.S.uMat (s' v)) *ᵥ y) ((S v)⁻¹ * (Mm * P * Mm⁻¹).map (phiV X v) * S v) :=
    FMm_mul (FMm_mul (FMm_inv hs'u (hS v) (hSu v)) (realFM X hzzL hK v)) (hS v)

  have hG : (S v)⁻¹ * (Mm * P * Mm⁻¹).map (phiV X v) * S v =
      (N v)⁻¹ * (sgnM D.R.rS * Xβ.map (phiV X v) * sgnM D.R.rS) * N v := by
    have hk := conj_key (phiV X v) (hSu v) hMmu hUu (X := Xβ)
    have e : (Mm * P * Mm⁻¹).map (phiV X v) = Mm.map (phiV X v) * (sgnM D.R.rS * ((U⁻¹).map (phiV X v) *
        Xβ.map (phiV X v) * U.map (phiV X v)) * sgnM D.R.rS) * (Mm⁻¹).map (phiV X v) := by
      rw [hPeq]; simp only [Matrix.map_mul, sgnM_map]
    rw [e]
    calc (S v)⁻¹ * (Mm.map (phiV X v) * (sgnM D.R.rS * ((U⁻¹).map (phiV X v) * Xβ.map (phiV X v) *
          U.map (phiV X v)) * sgnM D.R.rS) * (Mm⁻¹).map (phiV X v)) * S v
        = (N v)⁻¹ * ((N v) * ((S v)⁻¹ * (Mm.map (phiV X v) * (sgnM D.R.rS * ((U⁻¹).map (phiV X v) *
          Xβ.map (phiV X v) * U.map (phiV X v)) * sgnM D.R.rS) * (Mm⁻¹).map (phiV X v)) * S v)) :=
          (Matrix.nonsing_inv_mul_cancel_left _ _ (hNu v)).symm
      _ = _ := by rw [show N v = _ from rfl, hk]; simp only [hN, Matrix.mul_assoc]

  have hY : Yhat w (D.host.rdE : ℂ) (fun q => (D.host.rdE : ℂ) ^ (q.1.2.1 - q.1.1.1) *
      ((-1) ^ (D.R.rS - q.1.1.1) * (-1) ^ (D.R.rS - q.1.2.1)) * phiV X v (Xβ q.1.1 q.1.2)) =
      sgnM D.R.rS * Xβ.map (phiV X v) * sgnM D.R.rS - 1 := by
    simp only [hXβ]
    ext c d
    rw [Matrix.sub_apply, sgn_conj_apply, Matrix.map_apply]
    simp only [Yhat]
    split_ifs with hcd
    · rw [Matrix.one_apply_ne (ne_of_lt hcd.1), sub_zero]
      field_simp
    · by_cases hlt : c < d
      · have hb : Formalism.L2.SG.RealObj.blkOf w.1 c.1 ≠ Formalism.L2.SG.RealObj.blkOf w.1 d.1 := fun he => hcd ⟨hlt, he⟩
        rw [conjW_blk hβS c d hlt hb, map_zero, mul_zero, zero_mul, Matrix.one_apply_ne (ne_of_lt hlt), sub_zero]
      · rcases lt_or_eq_of_le (not_lt.1 hlt) with hgt | heq
        · rw [(hXup c d).1 hgt, map_zero, mul_zero, zero_mul, Matrix.one_apply_ne (ne_of_gt hgt), sub_zero]
        · rw [heq, (hXup c c).2 rfl, map_one, mul_one, Matrix.one_apply_eq, ← pow_add, ← two_mul, pow_mul]
          simp

  have hab : p.1.1 < p.1.2 := p.2.1
  have har : p.1.1.1 < D.R.rS := lt_of_lt_of_le hab (Nat.lt_succ_iff.1 p.1.2.2)
  show Formalism.L2.SG.RealObj.stCoord X u' w γw _ v p = Alin w (D.host.rdE : ℂ) (N v) _ p
  unfold Formalism.L2.SG.RealObj.stCoord
  rw [hgrp, hu, Alin_apply, hY]
  have hfrm : Formalism.L2.SG.RealObj.frm X u' D.host.rdE v p.1.2 =
      (((D.host.rdE : ℂ)) ^ (D.R.rS - p.1.2.1))⁻¹ • efr X u' v p.1.2 := rfl
  rw [hfrm, coef_efr X u' v hFM ⟨p.1.1.1, har⟩ p.1.2, hG]
  have hcs : (Fin.castSucc (⟨p.1.1.1, har⟩ : Fin D.R.rS)) = p.1.1 := Fin.ext rfl
  rw [hcs, conj_off (hNu v) (ne_of_lt hab)]
  have hpow : (D.host.rdE : ℂ) ^ (D.R.rS - p.1.1.1) =
      (D.host.rdE : ℂ) ^ (D.R.rS - p.1.2.1) * (D.host.rdE : ℂ) ^ (p.1.2.1 - p.1.1.1) := by
    rw [← pow_add]; congr 1
    have : (p.1.2 : ℕ) ≤ D.R.rS := Nat.lt_succ_iff.1 p.1.2.2
    have : (p.1.1 : ℕ) < p.1.2 := hab
    omega
  rw [hpow]
  field_simp
end Formalism.L2.SG.Pf.VolPinAsm
