-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.realBracket_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:49:00.457221+00:00
-- url     : https://prove2.me/submissions/482dc8bb-5a99-4335-beac-0b621d182b73

import Mathlib
import Definitions.hex_55.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcReal
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_3c.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConst
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_6a.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealPf
import Theorems.hex_d5.hex_4a.Thm_Formalism_L2_SG_Pf_NcReal_cooOf_eq
import Theorems.hex_c4.hex_ce.Thm_Formalism_L2_SG_Pf_NcReal_volU_succ
import Theorems.hex_67.hex_54.Thm_P2M_Formalism_L2_SG_Pf_NcReal_volU_pos__fceff3bac168
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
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
import Theorems.hex_1a.hex_3b.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_Tw_pos
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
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
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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


section
noncomputable section
namespace Formalism.L2.SG.Pf.NcReal
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {D : D7} (X : HidaSetting D)
section Steps
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf.WFL Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.MainNotions.S Matrix
variable {k r : ℕ}
end Steps
section StepsX
open Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.MainNotions.S Matrix
variable {D : D7} (X : HidaSetting D)
end StepsX
section Reduction
open Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.MainNotions.S Matrix
private theorem prod_two_pi_pow_div_factorial_eq_two_pow_mul_prod (k : ℕ) : Formalism.MainNotions.S.UnitaryVolumeMass.volU k =
    Formalism.MainNotions.S.UnitaryVolumeMass.volU (k - 1) * ((2 * Real.pi) ^ k / ((k - 1).factorial : ℝ)) := by
  cases k with
  | zero => simp [Formalism.MainNotions.S.UnitaryVolumeMass.volU]
  | succ j => rw [Nat.add_sub_cancel]; exact volU_succ j
end Reduction
end Formalism.L2.SG.Pf.NcReal
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {D : D7} (X : HidaSetting D)
open Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.MainNotions.S Matrix
namespace Formalism.L2.SG.Pf.NcReal
theorem _root_.solution (hP : ProdExact) (hA : AprimeInf) (hS : PlaceSplit)
    (hG : ∀ (n : ℕ) (ε : Fin n → Bool), Formalism.MainNotions.S.Gauge.GaugeDens ε) : RealBracket := by
  intro D X hb FdN FdN' u u' ψ hX hM hs hT a' ha' hAc
  have hGv : ∀ v : NumberField.InfinitePlace X.B.I.F, Formalism.MainNotions.S.Gauge.GaugeDens (X.B.I.ε v) := fun v => hG _ _
  obtain ⟨μN, μN', μH, μH', a, b, κ, κ', cN, cN', hsN, hsN', hsH, hsH', hpos, hN, hN', hH, hH', haH, hbH,
    hloc, hvN, hvN', hcN⟩ := hS X hb FdN FdN' u u' ψ hX hM hs hGv
  have hA' := hA X hb FdN FdN' u u' ψ hX hM hs hGv hT a' ha' hAc
  have hTu : 0 < Formalism.L2.SG.RealObj.Tw u := Formalism.L2.SG.RealObj.InfCut.ProductExactness.Tw_pos u
  have hTu' : 0 < Formalism.L2.SG.RealObj.Tw u' := Formalism.L2.SG.RealObj.InfCut.ProductExactness.Tw_pos u'
  have hV0 := volU_pos' D.R.k
  have hW0 := volU_pos' (D.R.k - 1)
  have hVW := prod_two_pi_pow_div_factorial_eq_two_pow_mul_prod D.R.k
  set T := Formalism.L2.SG.RealObj.Tw u with hTd
  set T' := Formalism.L2.SG.RealObj.Tw u' with hT'd
  set V := Formalism.MainNotions.S.UnitaryVolumeMass.volU D.R.k with hVd
  set W := Formalism.MainNotions.S.UnitaryVolumeMass.volU (D.R.k - 1) with hWd
  set Cv : NumberField.InfinitePlace X.B.I.F → ℝ := fun v => Formalism.MainNotions.S.Gauge.gaugeU (X.B.I.ε v) * V ^ 2 /
      ((T * T') ^ D.R.k * W * a v * b v * (κ v * κ' v)) with hCvd
  have hCv : ∀ v, 0 < Cv v := by
    intro v
    have hg := (hGv v).2
    obtain ⟨h1, h2, h3, h4⟩ := hpos v
    simp only [hCvd]
    positivity
  have hDis := hP X u u' μN μN' μH μH' Cv hsN hsN' hsH hsH' hCv hN hN' hH hH' hloc
  have hCoo := cooOf_eq X u u' 1 (∏ v, Cv v) (Finset.prod_pos fun v _ => hCv v) hDis
  haveI := hsH
  haveI := hsH'
  have hAu : (X.muH u Set.univ).toReal = ∏ v, a v := by
    rw [hH, Measure.pi_univ, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun v _ => by rw [haH v, ENNReal.toReal_ofReal (hpos v).1.le]
  have hBu : (X.muH u' Set.univ).toReal = ∏ v, b v := by
    rw [hH', Measure.pi_univ, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun v _ => by rw [hbH v, ENNReal.toReal_ofReal (hpos v).2.1.le]
  have hB0 : 0 < ∏ v, b v := Finset.prod_pos fun v _ => (hpos v).2.1
  have hprod : (∏ v, Cv v) * (∏ v, a v) * (∏ v, b v) * ((∏ v, κ v) * ∏ v, κ' v) =
      Formalism.MainNotions.S.AutInst.gaugeU X.B.I * (V ^ 2 / ((T * T') ^ D.R.k * W)) ^
        Fintype.card (NumberField.InfinitePlace X.B.I.F) := by
    simp only [← Finset.prod_mul_distrib]
    unfold Formalism.MainNotions.S.AutInst.gaugeU
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hpos v
    simp only [hCvd]
    first | (field_simp; ring) | field_simp
  have hF : (0 : ℝ) < ((D.R.k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hY : V ^ 2 / ((T * T') ^ D.R.k * W) = V * 2 ^ D.R.k * (Real.pi ^ D.R.k / ((D.R.k - 1).factorial : ℝ)) *
      (T ^ D.R.k)⁻¹ * (T' ^ D.R.k)⁻¹ := by
    rw [hVW]
    field_simp
    ring
  rw [hBu] at hA'
  rw [hCoo, hAu, hvN, hvN', hA']
  have e1 : (∏ v, Cv v) * (∏ v, a v) * ((∏ v, κ v) * cN) * ((∏ v, κ' v) * cN') =
      ((∏ v, Cv v) * (∏ v, a v) * (∏ v, b v) * ((∏ v, κ v) * ∏ v, κ' v)) * (cN * cN') / ∏ v, b v := by
    first | (field_simp; ring) | field_simp
  rw [e1, hprod, hcN, hY]
  simp only [_root_.zpow_neg, zpow_natCast, pow_mul, mul_pow, inv_pow]
  first | (field_simp; ring) | field_simp | ring
end Formalism.L2.SG.Pf.NcReal
