-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.IdBlocks.unfold_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:39:32.070555+00:00
-- url     : https://prove2.me/submissions/b3c3f874-731b-4654-8413-3903e07c4988

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Theorems.hex_bd.hex_0d.Thm_Formalism_L2_SG_TermOp_IdBlocks_schur_avg
import Theorems.hex_4c.hex_c7.Thm_Formalism_L2_SG_TermOp_IdBlocks_fund_vol
import Theorems.hex_61.hex_f3.Thm_Formalism_L2_SG_TermOp_IdBlocks_integrable_sq
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks
variable {G V : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [TopologicalSpace G]
  [OpensMeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
namespace Formalism.L2.SG.TermOp.IdBlocks
theorem _root_.solution (μG μN μH ν : Measure G) [SFinite μN] [IsFiniteMeasure μH]
    (S N H Γ Ω : Set G) (π : G → (V →L[ℂ] V)) (ψ : G → ℂ) (W : G → V)
    (hweil : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂μG = ∫⁻ x, (∫⁻ s, f (s * x) ∂((μN.prod μH).map (fun p => p.1 * p.2))) ∂ν)
    (hNS : N ⊆ S) (hHS : H ⊆ S) (hNH : ∀ n ∈ N, ∀ h ∈ H, n * h ∈ S)
    (hπm : ∀ a ∈ S, ∀ b ∈ S, π (a * b) = π a * π b) (hπN : ∀ n ∈ N, π n = 1)
    (hπu : ∀ g ∈ H, ∀ x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) (hψ : ∀ s ∈ S, ‖ψ s‖ = 1)
    (hW : ∀ s ∈ S, ∀ x, W (s * x) = ψ s • π s (W x)) (hWc : Continuous W)
    (hN : μN Nᶜ = 0) (hH : μH Hᶜ = 0) (hHi : ∀ g ∈ H, μH.map (fun x => g * x) = μH)
    (hπs : ∀ x, AEStronglyMeasurable (fun g => π g x) μH) (hirr : IrrOn H π)
    (hc : Γ.Countable) (hmul : ∀ a ∈ Γ, ∀ b ∈ Γ, a * b ∈ Γ) (hinv : ∀ a ∈ Γ, a⁻¹ ∈ Γ)
    (hNi : ∀ a ∈ Γ, μN.map (fun x => a * x) = μN) (hΩ : IsFundL Γ Ω) (ξ : V) :
    ∫⁻ x in Ω, ‖⟪W x, ξ⟫_ℂ‖ₑ ^ 2 ∂μG =
      μN Ω * ENNReal.ofReal (μH.real Set.univ * ‖ξ‖ ^ 2 / Module.finrank ℂ V) * ∫⁻ x, ‖W x‖ₑ ^ 2 ∂ν := by
  set c := ENNReal.ofReal (μH.real Set.univ * ‖ξ‖ ^ 2 / Module.finrank ℂ V) with hcdef
  set q : V → ℝ≥0∞ := fun v => ‖⟪v, ξ⟫_ℂ‖ₑ ^ 2 with hqdef
  have hq : Continuous q := (ENNReal.continuous_pow 2).comp (continuous_id.inner continuous_const).enorm
  set f : G → ℝ≥0∞ := Ω.indicator (fun x => q (W x)) with hfdef
  have hf : Measurable f := ((hq.comp hWc).measurable).indicator hΩ.1
  have hψq : ∀ s ∈ S, ∀ v, q (ψ s • v) = q v := by
    intro s hs v
    simp only [q]
    rw [← ofReal_norm, ← ofReal_norm, inner_smul_left, norm_mul, RCLike.norm_conj, hψ s hs, one_mul]
  have hqv : ∀ w : V, ∫⁻ h, q (π h w) ∂μH = c * ‖w‖ₑ ^ 2 := by
    intro w
    have hi := integrable_sq H π μH hH hπu hπs w ξ
    have e0 : ∀ h, q (π h w) = ENNReal.ofReal (‖⟪π h w, ξ⟫_ℂ‖ ^ 2) := by
      intro h; simp only [q]; rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [e0]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => by positivity),
      schur_avg H π μH hH (fun a ha b hb => hπm a (hHS ha) b (hHS hb)) hπu hHi
        (fun g => measurable_const_mul g) hπs hirr w ξ]
    rw [hcdef, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [← lintegral_indicator hΩ.1, hweil f hf]
  have hin : ∀ x, ∫⁻ s, f (s * x) ∂((μN.prod μH).map (fun p => p.1 * p.2)) = μN Ω * (c * ‖W x‖ₑ ^ 2) := by
    intro x
    rw [lintegral_map (f := fun s => f (s * x)) (hf.comp (measurable_mul_const x)) measurable_mul]
    rw [lintegral_prod_symm (f := fun a : G × G => f (a.1 * a.2 * x)) ((hf.comp (measurable_mul_const x)).comp measurable_mul).aemeasurable]
    have hHa : ∀ᵐ h ∂μH, h ∈ H := by rw [ae_iff]; exact hH
    have hNa : ∀ᵐ n ∂μN, n ∈ N := by rw [ae_iff]; exact hN
    have hae : ∀ᵐ h ∂μH, ∫⁻ n, f (n * h * x) ∂μN = μN Ω * q (π h (W x)) := by
      filter_upwards [hHa] with h hh
      have e1 : ∀ᵐ n ∂μN, f (n * h * x) = {n | n * (h * x) ∈ Ω}.indicator (fun _ => q (π h (W x))) n := by
        filter_upwards [hNa] with n hn
        have hnh : n * h ∈ S := hNH n hn h hh
        have hmem : (n ∈ {n | n * (h * x) ∈ Ω}) ↔ n * h * x ∈ Ω := by simp [mul_assoc]
        by_cases h1 : n * h * x ∈ Ω
        · rw [Set.indicator_of_mem (hmem.2 h1), hfdef, Set.indicator_of_mem h1]
          show q (W (n * h * x)) = q (π h (W x))
          rw [hW _ hnh, hψq _ hnh, hπm _ (hNS hn) _ (hHS hh), hπN n hn, one_mul]
        · rw [Set.indicator_of_notMem (fun h2 => h1 (hmem.1 h2)), hfdef, Set.indicator_of_notMem h1]
      rw [lintegral_congr_ae e1, lintegral_indicator_const (s := {n | n * (h * x) ∈ Ω}) ((measurable_mul_const (h * x)) hΩ.1),
        fund_vol Γ Ω μN hc hmul hinv hNi hΩ, mul_comm]
    have hqs : AEMeasurable (fun h => q (π h (W x))) μH :=
      (hq.comp_aestronglyMeasurable (hπs (W x))).aemeasurable
    rw [lintegral_congr_ae hae, lintegral_const_mul'' _ hqs, hqv]
  simp_rw [hin]
  have hm : Measurable (fun x => ‖W x‖ₑ ^ 2) := hWc.enorm.measurable.pow_const 2
  rw [lintegral_const_mul _ (hm.const_mul c), lintegral_const_mul _ hm, mul_assoc]
end Formalism.L2.SG.TermOp.IdBlocks
