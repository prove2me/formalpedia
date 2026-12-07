-- Prove2me | solution 2 for GlobalTheory.FrameChoice.one_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:24:46.674991+00:00
-- url     : https://prove2.me/submissions/29b82c3a-4249-4f51-8f6a-6c53a17bd6ec

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_e1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitriangularFrameChangeLocalScalings
import Definitions.hex_68.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeRationalFlagIffRationalUnipotStatement
import Definitions.hex_6e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PatternUnitriangularStrongApproximationStatement
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRationalFramesPrescribedLocalClasses
import Theorems.hex_24.hex_96.Thm_GlobalTheory_FrameChoice_uni_det
import Theorems.hex_4c.hex_70.Thm_GlobalTheory_FrameChoice_uni_mul
import Theorems.hex_1d.hex_53.Thm_GlobalTheory_FrameChoice_uni_inv
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_FrameChoice_uni_conj
import Theorems.hex_e8.hex_9e.Thm_GlobalTheory_FrameChoice_uni_map
import Theorems.hex_cf.hex_e2.Thm_GlobalTheory_FrameChoice_uni_one
import Theorems.hex_22.hex_a7.Thm_GlobalTheory_FrameChoice_chg_of
import Theorems.hex_1b.hex_16.Thm_GlobalTheory_FrameChoice_theta_ne
import Theorems.hex_df.hex_c9.Thm_GlobalTheory_FrameChoice_chg_scaled
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_b5.hex_35.Thm_Formalism_HermitianLattices_Ext_L3_HU_pow_mem
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_98.hex_6e.Thm_Formalism_L2_SG_Pf_LocFacts_isUnit_localConstant
import Theorems.hex_3f.hex_c0.Thm_Formalism_L2_SG_Pf_LocFacts_lf_mem_pow
import Theorems.hex_63.hex_d5.Thm_Formalism_L2_SG_Pf_dualLoc_holds
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_84.hex_8f.Thm_GlobalTheory_FlagChange_flag_change
import Theorems.hex_f3.hex_0b.Thm_GlobalTheory_HL_pattern_strong_approx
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
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_0f.hex_8d.Thm_PI_VolStabW_HasDens_le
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
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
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


section
noncomputable section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
  ValuativeRel Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BBTie
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FrameChoice
section Mat
variable {K : Type} [CommRing K] {n : ℕ}
end Mat
section Loc
variable {D : D7}
private theorem algebraMap_δ_mul_uP_mem_O (Z : LocDat D) (p : PlF D) :
    algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p) * (D.s.atP p).ιE (uP p : D.host.E) ∈ (Z.M p).L.O := by
  have h0 : ddS D ≠ 0 := by
    unfold ddS
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    exact Ideal.map_ne_bot_of_ne_bot (differentIdeal_ne_bot (A := ℤ))
  have hle0 : ddS D ≤ 1 := by
    unfold ddS
    exact FractionalIdeal.coeIdeal_le_one
  have h1 : (1 : D.host.E) ∈ (ddS D)⁻¹ ^ 1 := by
    rw [pow_one]
    have hle := FractionalIdeal.inv_anti_mono h0 one_ne_zero hle0
    rw [inv_one] at hle
    exact FractionalIdeal.one_le.mp hle
  obtain ⟨-, -, -, hO, -⟩ := Z.agree p
  have h2 := LocFacts.lf_mem_pow p dualLoc_holds Z 1 1 h1
  simp only [map_one, one_mul, pow_one] at h2
  rw [hO]
  exact h2
private theorem isUnit_algebraMap_δ_mul_uP (Z : LocDat D) (p : PlF D) :
    IsUnit (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p) * (D.s.atP p).ιE (uP p : D.host.E)) :=
  LocFacts.isUnit_localConstant p Z
private theorem isUnit_frFac' (Z : LocDat D) (p : PlF D) (a : Fin (D.R.rS + 1)) : IsUnit (frFac Z.δ p a) := by
  obtain ⟨u, hu⟩ := isUnit_algebraMap_δ_mul_uP Z p
  simp only [frFac]
  rw [← hu, ← Units.val_pow_eq_pow_val, Ring.inverse_unit]
  exact Units.isUnit _
end Loc
section Glob
variable {D : D7}
end Glob
end GlobalTheory.FrameChoice
end
end

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
  ValuativeRel Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BBTie
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameChoice
variable {D : D7}
namespace GlobalTheory.FrameChoice
theorem _root_.solution (Z : LocDat D) {T : D.host.E} (hT : T ≠ 0) (F : LFlag (VS D) D.R.rS T)
    (P : Finset (PlF D)) (f : ∀ p : PlF D, Fin (D.R.rS + 1) → Vp D p)
    (hf : ∀ p ∈ P, Tri (D.s.atP p).Ep (scaled Z p (frame F)) (f p)) :
    ∃ G : LFlag (VS D) D.R.rS T, Tri D.host.E (frame F) (frame G) ∧ G.zt = G.fl.z ∧
      (∀ p, p ∉ P → ∃ A : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep, Uni A ∧
        (∀ a b, A a b ∈ (Z.M p).L.O) ∧ Chg (scaled Z p (frame F)) A (scaled Z p (frame G))) ∧
      ∀ p ∈ P, ∃ A : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep, Uni A ∧
        (∀ a b, ∃ o ∈ (Z.M p).L.O, A a b - (1 : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep) a b =
          algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Formalism.MainNotions.S.LocNG.theta (Z.M p)) * o) ∧
        Chg (f p) A (scaled Z p (frame G)) := by
  classical
  have hψφ : ∀ p a, Ring.inverse (frFac Z.δ p a) * frFac Z.δ p a = 1 :=
    fun p a => Ring.inverse_mul_cancel _ (isUnit_frFac' Z p a)
  have hφψ : ∀ p a, frFac Z.δ p a * Ring.inverse (frFac Z.δ p a) = 1 :=
    fun p a => Ring.mul_inverse_cancel _ (isUnit_frFac' Z p a)
  have hdd : ∀ p : PlF D, Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) * Matrix.diagonal (frFac Z.δ p) = 1 := fun p => by
    rw [Matrix.diagonal_mul_diagonal]; simp only [hψφ]; exact Matrix.diagonal_one
  have hdd' : ∀ p : PlF D, Matrix.diagonal (frFac Z.δ p) * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) = 1 := fun p => by
    rw [Matrix.diagonal_mul_diagonal]; simp only [hφψ]; exact Matrix.diagonal_one
  have hint : ∀ (p : PlF D) (a b : Fin (D.R.rS + 1)), a ≤ b →
      Ring.inverse (frFac Z.δ p a) * frFac Z.δ p b ∈ (Z.M p).L.O := by
    intro p a b hab
    obtain ⟨u, hu⟩ := isUnit_algebraMap_δ_mul_uP Z p
    have hy := algebraMap_δ_mul_uP_mem_O Z p
    rw [← hu] at hy
    simp only [frFac]
    rw [← hu, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Ring.inverse_unit, Ring.inverse_unit,
      Ring.inverse_unit, inv_inv]
    have hk : D.R.rS - (a : ℕ) = ((b : ℕ) - a) + (D.R.rS - b) := by
      have h1 := b.isLt
      have h2 : (a : ℕ) ≤ b := hab
      omega
    rw [hk, ← Units.val_mul, pow_add, mul_inv_cancel_right, Units.val_pow_eq_pow_val]
    exact pow_mem hy _
  have hB : ∀ p : PlF D, ∃ B : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep,
      Uni B ∧ (p ∈ P → Chg (scaled Z p (frame F)) B (f p)) ∧ (p ∉ P → B = 1) := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨B, hBu, hBc⟩ := hf p hp
      exact ⟨B, hBu, fun _ => hBc, fun h => absurd hp h⟩
    · exact ⟨1, uni_one, fun h => absurd h hp, fun _ => rfl⟩
  choose B hBu hBc hB1 using hB
  have hdet : ∀ p, IsUnit (B p).det := fun p => by rw [uni_det (hBu p)]; exact isUnit_one
  have hsU : ∀ p : PlF D, Uni (Matrix.diagonal (frFac Z.δ p) * B p * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a))) :=
    fun p => uni_conj (hBu p) (frFac Z.δ p) (fun a => Ring.inverse (frFac Z.δ p a)) (hφψ p)
  obtain ⟨c, hcP, hcN⟩ : ∃ c : ∀ p : PlF D, ((D.s.atP p).Fp)ˣ,
      (∀ p ∈ P, ((c p : (D.s.atP p).Fp)) = Formalism.MainNotions.S.LocNG.theta (Z.M p)) ∧ (∀ p, p ∉ P → c p = 1) :=
    ⟨fun p => if p ∈ P then Units.mk0 (Formalism.MainNotions.S.LocNG.theta (Z.M p)) (theta_ne Z p) else 1,
      fun p hp => by simp [hp], fun p hp => by simp [hp]⟩
  have hcfin : {p : PlF D | ¬ ∃ u : (𝒪[(D.s.atP p).Fp])ˣ, ((u : 𝒪[(D.s.atP p).Fp]) : (D.s.atP p).Fp) = c p}.Finite := by
    refine P.finite_toSet.subset fun p hp => ?_
    by_contra hpP
    exact hp ⟨1, by rw [hcN p hpP]; simp⟩
  have hpat : ∀ (p : PlF D) (i j : Fin (D.R.rS + 1)), ¬ i < j → (Matrix.diagonal (frFac Z.δ p) * B p * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a))) i j = if i = j then 1 else 0 := by
    intro p i j hij
    rcases (not_lt.mp hij).lt_or_eq with h | h
    · rw [if_neg (ne_of_gt h)]; exact (hsU p).1 i j h
    · rw [h, if_pos rfl]; exact (hsU p).2 i
  obtain ⟨t, ht, hts⟩ : ∃ t : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E,
      (∀ i j, ¬ i < j → t i j = if i = j then 1 else 0) ∧
      ∀ (p : PlF D) (i j : Fin (D.R.rS + 1)), ∃ o ∈ (Z.M p).L.O,
        ((Matrix.diagonal (frFac Z.δ p) * B p * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)))⁻¹ * t.map (D.s.atP p).ιE - 1) i j =
          algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (c p : (D.s.atP p).Fp) * o := by
    refine GlobalTheory.HL.pattern_strong_approx (GlobalTheory.HL.placesOf Z) (D.R.rS + 1) (fun i j => i < j) (fun i j h => h)
      (fun i j l h1 h2 => h1.trans h2) c hcfin (fun p => Matrix.diagonal (frFac Z.δ p) * B p * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a))) hpat ?_
    refine P.finite_toSet.subset fun p hp => ?_
    by_contra hpP
    apply hp
    intro i j
    show (Matrix.diagonal (frFac Z.δ p) * B p * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a))) i j ∈ (Z.M p).L.O
    rw [hB1 p hpP, mul_one, hdd' p, Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  have htu : Uni t := ⟨fun a b hab => by rw [ht a b (not_lt.mpr hab.le), if_neg (ne_of_gt hab)],
    fun a => by rw [ht a a (lt_irrefl a), if_pos rfl]⟩
  obtain ⟨F₁, hF₁⟩ := (GlobalTheory.FlagChange.flag_change D F hT).1 t htu
  have hsc : ∀ p : PlF D, Chg (scaled Z p (frame F)) (Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) * t.map (D.s.atP p).ιE * Matrix.diagonal (frFac Z.δ p)) (scaled Z p (frame F₁)) :=
    fun p => chg_scaled Z p hF₁
  refine ⟨⟨F₁.fl, F₁.fl.z⟩, ⟨t, htu, hF₁⟩, rfl, fun p hp => ?_, fun p hp => ?_⟩
  · refine ⟨Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) * t.map (D.s.atP p).ιE * Matrix.diagonal (frFac Z.δ p), uni_conj (uni_map _ htu) _ _ (hψφ p), fun a b => ?_, hsc p⟩
    obtain ⟨o, ho, heq⟩ := hts p a b
    rw [hB1 p hp, mul_one, hdd' p,
      show ((1 : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep))⁻¹ = 1 from Matrix.inv_eq_left_inv (mul_one 1), one_mul, hcN p hp, Units.val_one, map_one, one_mul,
      Matrix.sub_apply, Matrix.map_apply] at heq
    have hti : (D.s.atP p).ιE (t a b) ∈ (Z.M p).L.O := by
      rw [← sub_add_cancel ((D.s.atP p).ιE (t a b)) ((1 : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep) a b), heq]
      refine add_mem ho ?_
      rw [Matrix.one_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
    rcases lt_or_ge b a with hab | hab
    · rw [htu.1 a b hab, map_zero, mul_zero, zero_mul]; exact zero_mem _
    · rw [mul_right_comm]; exact mul_mem (hint p a b hab) hti
  · have hsinv : (Matrix.diagonal (frFac Z.δ p) * B p * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)))⁻¹ = Matrix.diagonal (frFac Z.δ p) * (B p)⁻¹ * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) := by
      apply Matrix.inv_eq_right_inv
      calc Matrix.diagonal (frFac Z.δ p) * B p * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) * (Matrix.diagonal (frFac Z.δ p) * (B p)⁻¹ * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)))
          = Matrix.diagonal (frFac Z.δ p) * (B p * (Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) * Matrix.diagonal (frFac Z.δ p)) * (B p)⁻¹) * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) := by simp only [mul_assoc]
        _ = 1 := by rw [hdd p, mul_one, Matrix.mul_nonsing_inv _ (hdet p), mul_one, hdd' p]
    have hA : (B p)⁻¹ * (Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) * t.map (D.s.atP p).ιE * Matrix.diagonal (frFac Z.δ p)) - 1 =
        Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) * ((Matrix.diagonal (frFac Z.δ p) * B p * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)))⁻¹ * t.map (D.s.atP p).ιE - 1) * Matrix.diagonal (frFac Z.δ p) := by
      rw [hsinv, mul_sub, sub_mul, mul_one, hdd p]
      simp only [← mul_assoc]
      rw [hdd p, one_mul]
    refine ⟨(B p)⁻¹ * (Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) * t.map (D.s.atP p).ιE * Matrix.diagonal (frFac Z.δ p)),
      uni_mul (uni_inv (hBu p)) (uni_conj (uni_map _ htu) _ _ (hψφ p)), fun a b => ?_, ?_⟩
    · have hE := congrFun (congrFun hA a) b
      rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at hE
      rcases lt_or_ge a b with hab | hab
      · obtain ⟨o, ho, ho'⟩ := hts p a b
        refine ⟨Ring.inverse (frFac Z.δ p a) * frFac Z.δ p b * o, mul_mem (hint p a b hab.le) ho, ?_⟩
        rw [hE, ho', hcP p hp]
        ring
      · have hU := uni_mul (uni_inv (hsU p)) (uni_map (D.s.atP p).ιE htu)
        have h0 : ((Matrix.diagonal (frFac Z.δ p) * B p * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)))⁻¹ * t.map (D.s.atP p).ιE - 1) a b = 0 := by
          rw [Matrix.sub_apply]
          rcases hab.lt_or_eq with h | h
          · rw [hU.1 a b h, Matrix.one_apply_ne (ne_of_gt h), sub_zero]
          · rw [h, hU.2, Matrix.one_apply_eq, sub_self]
        refine ⟨0, zero_mem _, ?_⟩
        rw [hE, h0, mul_zero, zero_mul, mul_zero]
    · refine chg_of (hBc p hp) ?_
      rw [← mul_assoc, Matrix.mul_nonsing_inv _ (hdet p), one_mul]
      exact hsc p
end GlobalTheory.FrameChoice
