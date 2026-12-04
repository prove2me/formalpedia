-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameNormalVectorScalars.agree_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:52:14.653496+00:00
-- url     : https://prove2.me/submissions/9d210665-e5b9-4e6b-a195-1bfe82ba1816

import Mathlib
import Definitions.hex_90.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_FrameZEqLinZu
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_e7.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGenerators_ScalarEquivOfGen
import Definitions.hex_a2.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ScalarAgreeRatCOfScalT
import Theorems.hex_44.hex_19.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameNormalVectorScalars_gval_ne
import Theorems.hex_91.hex_03.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameNormalVectorScalars_firstNormal_e
import Theorems.hex_37.hex_aa.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameNormalVectorScalars_firstNormal_z
import Theorems.hex_d1.hex_58.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameNormalVectorScalars_secondNormal_e
import Theorems.hex_65.hex_79.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameNormalVectorScalars_secondNormal_z
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_05.hex_a3.Thm_Formalism_L2_SG_Corank_finrank_VS
import Theorems.hex_89.hex_78.Thm_Formalism_L2_SG_Corank_tu_ne_zero
import Theorems.hex_e3.hex_80.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_det_of_ker
import Theorems.hex_e6.hex_3c.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_det_of_lker
import Theorems.hex_a5.hex_15.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_firstNormal_mem_Xplus
import Theorems.hex_5b.hex_a9.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_fixedX
import Theorems.hex_92.hex_42.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_frame_e
import Theorems.hex_cb.hex_38.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_frame_z_eq_lin_zu
import Theorems.hex_2a.hex_d6.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_frame_zt
import Theorems.hex_e1.hex_71.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_ker_of_det
import Theorems.hex_51.hex_f7.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_lin_iso
import Theorems.hex_be.hex_ec.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_linsymm_toV
import Theorems.hex_ba.hex_12.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_orthogonal_ofV
import Theorems.hex_35.hex_77.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_orthogonal_toV
import Theorems.hex_4b.hex_ae.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_secondNormal_mem_Xplus
import Theorems.hex_73.hex_53.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_secondNormal_toV
import Theorems.hex_de.hex_9b.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_symm_frameX
import Theorems.hex_a3.hex_b6.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_wperp_of
import Theorems.hex_82.hex_3f.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_firstNormal_transport
import Theorems.hex_32.hex_c8.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_ker_transport
import Theorems.hex_ed.hex_ef.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_ker_transport_rev
import Theorems.hex_b0.hex_8e.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_orthogonal_transport
import Theorems.hex_e3.hex_0f.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_secondNormal_transport
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_76.hex_04.Thm_P2M_PI_UnitaryGroupMassFormula_ScalEquivGen_thEq__Q_9099e00d716d
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_b1.hex_f4.Thm_PI_ScalarPairDr_W_mem_orth_Xplus
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_6d.hex_f3.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_ndOfQ
import Theorems.hex_41.hex_3a.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_thEqQ
import Theorems.hex_c8.hex_c7.Thm_PI_UnitaryGroupMassFormula_ScalarEquivalenceHermitianSpace_finrank_VS
import Theorems.hex_a9.hex_41.Thm_PI_UnitaryGroupMassFormula_ScalarEquivalenceHermitianSpace_tu_ne_zero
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
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
  Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameNormalVectorScalars
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
variable (s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u'))
namespace Formalism.L2.SG.Pf.RowForm.ClassFrameNormalVectorScalars
theorem _root_.solution (s₁ s₂ : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u'))
    (hG₁ : (Y.tO u u').G s₁ ≠ 0) (hG₂ : (Y.tO u u').G s₂ ≠ 0) (hl : s₁.lam = s₂.lam)
    (hs0 : Lat.s0 s₁.lam (lf D (X.Fu u)) s₁.frame s₂.frame (s₂.lin * s₁.lin⁻¹) D.R.k = 1)
    (hsc : IsScalar s₁.lam (lf D (X.Fu u)) s₁.frame s₂.frame (s₂.lin * s₁.lin⁻¹)) :
    nu1E X u u' (Mof X Y u u' s₁) - nu1E X u u' (Mof X Y u u' s₂) ∈ WperpE X u ∧
      nu2E X u u' (Mof X Y u u' s₁) (Miof X Y u u' s₁) - nu2E X u u' (Mof X Y u u' s₂) (Miof X Y u u' s₂) ∈
        WperpE X u' ∧
      ∀ y₂, orthogonalComplementRational X u u' (Mof X Y u u' s₂) y₂ →
        ∃ y₁, orthogonalComplementRational X u u' (Mof X Y u u' s₁) y₁ ∧ y₁ - y₂ ∈ WperpE X u ∧
          Miof X Y u u' s₁ *ᵥ y₁ - Miof X Y u u' s₂ *ᵥ y₂ ∈ WperpE X u' := by
  have hRL : IsRowLat D (X.Fu u) s₁.lam := (Y.rowsOK u).1 s₁.lam s₁.mem
  obtain ⟨_, ⟨hlat, _, hlift, _⟩, _⟩ := hRL
  have hL₁ : IsLift s₁.lam s₁.frame := s₁.rep.2.2.2.2.1
  have hL₂ : IsLift s₁.lam s₂.frame := by rw [hl]; exact s₂.rep.2.2.2.2.1
  have gv₁ := gval_ne X Y u u' s₁ hG₁
  have gv₂ := gval_ne X Y u u' s₂ hG₂
  have nd₁ := PI.UnitaryGroupMassFormula.ScalEquivGen.ndOfQ hlat hlift hL₁ gv₁
  have nd₂ := PI.UnitaryGroupMassFormula.ScalEquivGen.ndOfQ hlat hlift hL₂ gv₂
  have hdim := PI.UnitaryGroupMassFormula.ScalarEquivalenceHermitianSpace.finrank_VS D
  have hTh := PI.UnitaryGroupMassFormula.ScalEquivGen.thEqQ hdim nd₁ hs0
  have hTh'' := PI.UnitaryGroupMassFormula.ScalEquivGen.thEq''Q hlat hdim nd₁ nd₂ hs0
  have hz₁ := frame_zt X Y u u' s₁
  have hz₂ := frame_zt X Y u u' s₂
  have hT0 := PI.UnitaryGroupMassFormula.ScalarEquivalenceHermitianSpace.tu_ne_zero D u
  have hT0' := PI.UnitaryGroupMassFormula.ScalarEquivalenceHermitianSpace.tu_ne_zero D u'
  have hi : s₂.lin * s₁.lin⁻¹ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT :=
    Subgroup.mul_mem _ (lin_iso X Y u u' s₂) (Subgroup.inv_mem _ (lin_iso X Y u u' s₁))
  have hβ : ∀ x, (s₂.lin * s₁.lin⁻¹) x = s₂.lin (s₁.lin.symm x) := fun x => rfl
  have hβe : ∀ b, (s₂.lin * s₁.lin⁻¹) (s₁.frame.fl.e b) = s₂.frame.fl.e b := by
    intro b; rw [hβ, frame_e, frame_e, LinearEquiv.symm_apply_apply]
  have hβz : (s₂.lin * s₁.lin⁻¹) s₁.frame.fl.z = s₂.frame.fl.z := by
    rw [hβ, frame_z_eq_lin_zu, frame_z_eq_lin_zu, LinearEquiv.symm_apply_apply]
  have hdet : (ZE X u u' (Mof X Y u u' s₁)).det = 0 ↔ (ZE X u u' (Mof X Y u u' s₂)).det = 0 := by
    constructor
    · intro h
      obtain ⟨d, hd, hdO, hd0⟩ := ker_of_det X Y u u' s₁ gv₁ h
      obtain ⟨d₂, hd₂, hd₂O, hd₂0⟩ := ker_transport hlat rfl hz₁ hz₂ gv₁ hTh'' hsc hd hdO hd0
      exact det_of_ker X Y u u' s₂ hd₂ hd₂O hd₂0
    · intro h
      obtain ⟨d, hd, hdO, hd0⟩ := ker_of_det X Y u u' s₂ gv₂ h
      obtain ⟨d₁, hd₁, hd₁O, hd₁0⟩ := ker_transport_rev hlat rfl hz₁ hz₂ gv₂ hTh hsc hd hdO hd0
      exact det_of_ker X Y u u' s₁ hd₁ hd₁O hd₁0
  refine ⟨?_, ?_, ?_⟩
  ·
    by_cases h₁ : (ZE X u u' (Mof X Y u u' s₁)).det = 0
    · have h₂ := hdet.1 h₁
      simp [nu1E, h₁, h₂]
    have h₂ : (ZE X u u' (Mof X Y u u' s₂)).det ≠ 0 := fun h => h₁ (hdet.2 h)
    obtain ⟨ν, hνm, hνe, hνz, hνd⟩ := firstNormal_transport hlat rfl hz₁ hz₂ hT0 hTh'' hsc (firstNormal_mem_Xplus X Y u u' s₁)
      (firstNormal_e X Y u u' s₁ h₁) (firstNormal_z X Y u u' s₁ h₁)
    have hνeq : ν = Formalism.L2.SG.Pf.Level.toV X (nu1E X u u' (Mof X Y u u' s₂)) := by
      by_contra hne
      apply h₂
      refine det_of_ker X Y u u' s₂ (Submodule.sub_mem _ hνm (firstNormal_mem_Xplus X Y u u' s₂)) ?_ (sub_ne_zero.2 hne)
      rw [PI.ScalarPairDr.W.mem_orth_Xplus (S := VS D) (X.Fu u)]
      refine ⟨fun a => ?_, ?_⟩
      · rw [map_sub]
        have e1 := hνe a
        have e2 := firstNormal_e X Y u u' s₂ h₂ a
        simp only at e1
        rw [e1, e2, sub_zero]
      · rw [map_sub]
        have e1 := hνz
        simp only at e1
        rw [e1, firstNormal_z X Y u u' s₂ h₂, sub_self]
    apply wperp_of X u
    rw [Formalism.L2.SG.Pf.Level.toV_sub, ← hνeq]
    exact fixedX X u _ hνd
  ·
    by_cases h₁ : (ZE X u u' (Mof X Y u u' s₁)).det = 0
    · have h₂ := hdet.1 h₁
      simp [nu2E, h₁, h₂]
    have h₂ : (ZE X u u' (Mof X Y u u' s₂)).det ≠ 0 := fun h => h₁ (hdet.2 h)
    obtain ⟨x, hxm, hxe, hxz, hxd⟩ := secondNormal_transport hlat rfl hz₁ hz₂ hT0' hi hβe hβz hTh'' hsc
      (secondNormal_mem_Xplus X Y u u' s₁) (secondNormal_e X Y u u' s₁ h₁) (secondNormal_z X Y u u' s₁ h₁)
    have hxeq : x = Formalism.L2.SG.Pf.Level.toV X (x2E X u u' (Mof X Y u u' s₂)) := by
      by_contra hne
      apply h₂
      refine det_of_lker X Y u u' s₂ (Submodule.sub_mem _ hxm (secondNormal_mem_Xplus X Y u u' s₂)) ?_ (sub_ne_zero.2 hne)
      intro b
      refine Fin.lastCases ?_ (fun i => ?_) b
      · simp only [FlagG.fvec, Fin.snoc_last]
        rw [map_sub, LinearMap.sub_apply, hxz, secondNormal_z X Y u u' s₂ h₂, sub_self]
      · simp only [FlagG.fvec, Fin.snoc_castSucc]
        rw [map_sub, LinearMap.sub_apply, hxe i, secondNormal_e X Y u u' s₂ h₂ i, sub_self]
    apply wperp_of X u'
    rw [Formalism.L2.SG.Pf.Level.toV_sub, secondNormal_toV, secondNormal_toV, ← hxeq]
    have key : s₂.lin.symm x = s₁.lin.symm ((s₂.lin * s₁.lin⁻¹).symm x) := by
      rw [LinearEquiv.symm_apply_eq, ← hβ, LinearEquiv.apply_symm_apply]
    rw [key, ← map_sub, ← neg_sub, map_neg]
    exact Submodule.neg_mem _ (symm_frameX X Y u u' s₁ hxd)
  ·
    intro y₂ hy₂
    have hV := orthogonal_toV (Λ := s₁.lam) X Y u u' s₂ hy₂
    obtain ⟨y₁, hy₁, hd1, hd2⟩ := orthogonal_transport hTh'' hV
    refine ⟨X.crd y₁, orthogonal_ofV X Y u u' s₁ hlat hlift hL₁ hy₁, ?_, ?_⟩
    · apply wperp_of X u
      rw [Formalism.L2.SG.Pf.Level.toV_sub, Formalism.L2.SG.Pf.Level.toV_crd]
      exact fixedX X u _ hd1
    · apply wperp_of X u'
      rw [Formalism.L2.SG.Pf.Level.toV_sub, ← linsymm_toV, ← linsymm_toV, Formalism.L2.SG.Pf.Level.toV_crd]
      have key : s₁.lin.symm y₁ = s₂.lin.symm ((s₂.lin * s₁.lin⁻¹) y₁) := by
        rw [hβ, LinearEquiv.symm_apply_apply]
      rw [key, ← map_sub]
      exact symm_frameX X Y u u' s₂ hd2
end Formalism.L2.SG.Pf.RowForm.ClassFrameNormalVectorScalars
