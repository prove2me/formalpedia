-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WuDec.locEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:22:08.768662+00:00
-- url     : https://prove2.me/submissions/818df667-fffa-4253-847a-378d03f005b2

import Mathlib
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_9e.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TensInt
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
import Definitions.hex_c0.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LintegralFinProd
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Theorems.hex_a3.hex_4c.Thm_Formalism_L2_SG_Pf_WuDec_mul_mem_Sloc
import Theorems.hex_7a.hex_14.Thm_Formalism_L2_SG_Pf_WuDec_norm_Wu
import Theorems.hex_1f.hex_5b.Thm_Formalism_L2_SG_Pf_WuDec_exists_Wu_ne
import Theorems.hex_b3.hex_6e.Thm_Formalism_L2_SG_Pf_WuDec_single_mem
import Theorems.hex_3d.hex_f5.Thm_Formalism_L2_SG_Pf_WuDec_Nloc_sub
import Theorems.hex_6e.hex_65.Thm_Formalism_L2_SG_Pf_WuDec_Hloc_sub
import Theorems.hex_20.hex_17.Thm_Formalism_L2_SG_Pf_WuDec_psiV_one
import Theorems.hex_ee.hex_78.Thm_Formalism_L2_SG_Pf_WuDec_single_mul
import Theorems.hex_a6.hex_c5.Thm_Formalism_L2_SG_Pf_WuDec_single_mem_N
import Theorems.hex_26.hex_4f.Thm_Formalism_L2_SG_Pf_WuDec_single_mem_H
import Theorems.hex_b7.hex_b2.Thm_Formalism_L2_SG_Pf_WuDec_matW_single_ne
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_74.hex_50.Thm_Formalism_L2_SG_Pf_WuDec_tens_smul
import Theorems.hex_0c.hex_5c.Thm_Formalism_L2_SG_Pf_WuDec_tens_update_inj
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WuDec
open Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
open Classical
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.WuDec
theorem _root_.solution (v : InfinitePlace X.B.I.F) (m : Formalism.REAL.UJ (X.B.I.ε v)) (hm : m ∈ Nloc X u v)
    (h : Formalism.REAL.UJ (X.B.I.ε v)) (hh : h ∈ Hloc X u v) (x : Formalism.REAL.UJ (X.B.I.ε v)) :
    X.Wloc u v (m * h * x) =
      psiV X u v (uMat (m * h)) • X.piLoc u v (matW X.B.I (X.wfr u v) v (single X v h)) (X.Wloc u v x) := by
  obtain ⟨x0, hx0⟩ := exists_Wu_ne X u
  have hne : ∀ w, X.Wloc u w (x0 w) ≠ 0 := by
    have : ∏ w, ‖X.Wloc u w (x0 w)‖ ≠ 0 := by rw [← norm_Wu]; exact norm_ne_zero_iff.2 hx0
    exact fun w => norm_ne_zero_iff.1 ((Finset.prod_ne_zero_iff.1 this) w (Finset.mem_univ w))
  set xx : X.B.I.Ginf := Function.update x0 v x with hxx
  set ξ0 : ∀ w, X.Vloc u w := fun w => X.Wloc u w (x0 w) with hξ0
  have hmS : m ∈ Sloc X u v := Nloc_sub X u v hm
  have hhS : h ∈ Sloc X u v := Hloc_sub X u v hh
  have hS : single X v (m * h) ∈ X.SinfU u := single_mem X u v (mul_mem_Sloc X u v hmS hhS)
  have hg := (X.Wu_spec u).1 (single X v (m * h)) hS xx
  have hpi : X.piU u (single X v (m * h)) = X.piU u (single X v h) := by
    rw [single_mul, (X.piU_rep u).2.1 _ (single_mem X u v hmS) _ (single_mem X u v hhS),
      (X.piU_rep u).2.2.2.1 _ (single_mem_N X u v hm), one_mul]
  have hpsi : psiInf X.B.I X.B.g (fun a => crdOf X.B.I X.ιE X.bas (X.eX a))
      (fun a => crdOf X.B.I X.ιE X.bas (X.fY a)) (crdOf X.B.I X.ιE X.bas (X.zu u)) (single X v (m * h)) =
      psiV X u v (uMat (m * h)) := by
    unfold psiInf
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
    have h1 : ∏ w ∈ Finset.univ.erase v, psiR (X.B.I.ε w) X.B.g (fun a => rv X.B.I w (X.eR a))
        (fun a => rv X.B.I w (X.fR a)) (rv X.B.I w (X.zR u)) (uMat (single X v (m * h) w)) = 1 := by
      refine Finset.prod_eq_one fun w hw => ?_
      simp only [single, Function.update_of_ne (Finset.ne_of_mem_erase hw), Pi.one_apply]
      exact psiV_one X u w
    rw [show (fun a => crdOf X.B.I X.ιE X.bas (X.eX a)) = X.eR from rfl,
      show (fun a => crdOf X.B.I X.ιE X.bas (X.fY a)) = X.fR from rfl,
      show crdOf X.B.I X.ιE X.bas (X.zu u) = X.zR u from rfl]
    rw [h1, mul_one]
    simp only [single, Function.update_self]
    rfl
  rw [hpi, hpsi, X.Wu_tens, X.Wu_tens, X.tensU_equiv u _ (single_mem_H X u v hh)] at hg
  have hL : (fun w => X.Wloc u w ((single X v (m * h) * xx) w)) =
      Function.update ξ0 v (X.Wloc u v (m * h * x)) := by
    funext w
    by_cases hw : w = v
    · subst hw; simp [single, hxx]
    · simp [single, hxx, hξ0, Function.update_of_ne hw]
  have hR : (fun w => X.piLoc u w (matW X.B.I (X.wfr u w) w (single X v h)) (X.Wloc u w (xx w))) =
      Function.update ξ0 v (X.piLoc u v (matW X.B.I (X.wfr u v) v (single X v h)) (X.Wloc u v x)) := by
    funext w
    by_cases hw : w = v
    · subst hw; simp [hxx]
    · rw [Function.update_of_ne hw, matW_single_ne X u v w hw, (X.piLoc_type u w).2.2.1.1.1]
      simp [hxx, hξ0, Function.update_of_ne hw]
  rw [hL, hR] at hg
  set a := X.piLoc u v (matW X.B.I (X.wfr u v) v (single X v h)) (X.Wloc u v x)
  have hsm : psiV X u v (uMat (m * h)) • X.tensU u (Function.update ξ0 v a) =
      X.tensU u (Function.update ξ0 v (psiV X u v (uMat (m * h)) • a)) := by
    have := tens_smul (X.tensU_inner u) (Function.update (fun _ => (1 : ℂ)) v (psiV X u v (uMat (m * h))))
      (Function.update ξ0 v a)
    rw [Finset.prod_update_of_mem (Finset.mem_univ v), Finset.prod_const_one, mul_one] at this
    rw [← this]
    congr 1
    funext w
    by_cases hw : w = v
    · subst hw; simp
    · simp [Function.update_of_ne hw]
  rw [hsm] at hg
  exact tens_update_inj (X.tensU_inner u) ξ0 v (fun w _ => hne w) _ _ hg
end Formalism.L2.SG.Pf.WuDec
