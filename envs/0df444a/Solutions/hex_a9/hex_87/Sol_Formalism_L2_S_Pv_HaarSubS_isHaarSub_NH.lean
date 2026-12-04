-- Prove2me | solution 1 for Formalism.L2.S.Pv.HaarSubS.isHaarSub_NH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:46:56.691754+00:00
-- url     : https://prove2.me/submissions/6efe2ad0-8ca8-4bbe-b586-09a79423b6e0

import Mathlib
import Definitions.hex_75.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyInst
import Definitions.hex_01.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubS
import Definitions.hex_e9.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HJSpanLtZero
import Definitions.hex_28.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSAsm
import Theorems.hex_09.hex_dd.Thm_Formalism_L2_S_Pv_HaarSubS_lint_left
import Theorems.hex_85.hex_28.Thm_Formalism_L2_S_Pv_HaarSubS_lint_right
import Theorems.hex_c3.hex_80.Thm_Formalism_L2_S_Pv_HaarSubS_lint_inv
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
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



set_option autoImplicit false
noncomputable section
open MeasureTheory Measure NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.HaarSubS
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.EnergyAbs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
namespace Formalism.L2.S.Pv.HaarSubS
theorem _root_.solution [LocallyCompactSpace G] [T2Space G] {S N H : Set G} {μN μH : Measure G}
    [SigmaFinite μN] [SigmaFinite μH]
    (hSc : IsClosed S) (h1 : (1 : G) ∈ S) (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hinv : ∀ a ∈ S, a⁻¹ ∈ S)
    (hHc : IsCompact H) (hHinv : ∀ h ∈ H, h⁻¹ ∈ H) (hnorm : ∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N)
    (hNH : ∀ n ∈ N, ∀ h ∈ H, n * h ∈ S) (hdec : ∀ s ∈ S, ∃ n ∈ N, ∃ h ∈ H, s = n * h)
    (hN0 : μN ≠ 0) (hNc : μN Nᶜ = 0) (hNl : ∀ n ∈ N, μN.map (fun x => n * x) = μN)
    (hH0 : μH ≠ 0) (hHcc : μH Hᶜ = 0) (hHl : ∀ h ∈ H, μH.map (fun x => h * x) = μH)
    (hNk : ∀ K : Set G, IsCompact K → μN K < ⊤) (hNr : ∀ n ∈ N, μN.map (fun x => x * n) = μN)
    (hNi : μN.map (fun x => x⁻¹) = μN) (hconj : ∀ h ∈ H, μN.map (fun x => h * x * h⁻¹) = μN)
    (hHf : IsFiniteMeasure μH) (hHr : ∀ h ∈ H, μH.map (fun x => x * h) = μH)
    (hHi : μH.map (fun x => x⁻¹) = μH) :
    IsHaarSub S ((μN.prod μH).map (fun p => p.1 * p.2)) := by
  haveI := hHf
  have hmul_m : Measurable fun p : G × G => p.1 * p.2 := measurable_fst.mul measurable_snd
  have key : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂((μN.prod μH).map (fun p => p.1 * p.2)) = ∫⁻ n, ∫⁻ h, f (n * h) ∂μH ∂μN := by
    intro f hf
    rw [lintegral_map hf hmul_m]
    exact lintegral_prod _ (hf.comp hmul_m).aemeasurable
  have hcpt : ∀ K : Set G, IsCompact K → (μN.prod μH).map (fun p => p.1 * p.2) K < ⊤ := by
    intro K hK
    rw [Measure.map_apply hmul_m hK.isClosed.measurableSet]
    have hTc : IsCompact ((fun p : G × G => p.1 * p.2⁻¹) '' (K ×ˢ H)) :=
      (hK.prod hHc).image (continuous_fst.mul continuous_snd.inv)
    have hsub : (fun p : G × G => p.1 * p.2) ⁻¹' K ⊆
        ((fun p : G × G => p.1 * p.2⁻¹) '' (K ×ˢ H)) ×ˢ H ∪ Set.univ ×ˢ Hᶜ := by
      rintro ⟨n, h⟩ hnh
      by_cases hh : h ∈ H
      · left
        exact ⟨⟨(n * h, h), ⟨hnh, hh⟩, by simp⟩, hh⟩
      · right
        exact ⟨Set.mem_univ _, hh⟩
    calc (μN.prod μH) ((fun p : G × G => p.1 * p.2) ⁻¹' K)
        ≤ (μN.prod μH) (((fun p : G × G => p.1 * p.2⁻¹) '' (K ×ˢ H)) ×ˢ H ∪ Set.univ ×ˢ Hᶜ) :=
          measure_mono hsub
      _ ≤ (μN.prod μH) (((fun p : G × G => p.1 * p.2⁻¹) '' (K ×ˢ H)) ×ˢ H) +
            (μN.prod μH) (Set.univ ×ˢ Hᶜ) := measure_union_le _ _
      _ = μN ((fun p : G × G => p.1 * p.2⁻¹) '' (K ×ˢ H)) * μH H + μN Set.univ * μH Hᶜ := by
          rw [Measure.prod_prod, Measure.prod_prod]
      _ < ⊤ := by
          rw [hHcc, mul_zero, add_zero]
          exact ENNReal.mul_lt_top (hNk _ hTc) (measure_lt_top μH H)
  unfold IsHaarSub
  refine ⟨hSc, h1, hmul, hinv, ?_, ?_, ?_, ?_, hcpt, ?_, ?_⟩
  · haveI : IsFiniteMeasureOnCompacts ((μN.prod μH).map (fun p => p.1 * p.2)) := ⟨hcpt⟩
    infer_instance
  · rw [Ne, ← Measure.measure_univ_eq_zero, Measure.map_apply hmul_m MeasurableSet.univ, Set.preimage_univ,
      ← Set.univ_prod_univ, Measure.prod_prod, mul_eq_zero, not_or, Measure.measure_univ_eq_zero,
      Measure.measure_univ_eq_zero]
    exact ⟨hN0, hH0⟩
  · rw [Measure.map_apply hmul_m hSc.measurableSet.compl]
    refine le_antisymm ?_ (by positivity)
    have hsub : (fun p : G × G => p.1 * p.2) ⁻¹' Sᶜ ⊆ Nᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ Hᶜ := by
      rintro ⟨n, h⟩ hnh
      by_cases hn : n ∈ N
      · by_cases hh : h ∈ H
        · exact absurd (hNH n hn h hh) hnh
        · right
          exact ⟨Set.mem_univ _, hh⟩
      · left
        exact ⟨hn, Set.mem_univ _⟩
    calc (μN.prod μH) ((fun p : G × G => p.1 * p.2) ⁻¹' Sᶜ)
        ≤ (μN.prod μH) (Nᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ Hᶜ) := measure_mono hsub
      _ ≤ (μN.prod μH) (Nᶜ ×ˢ Set.univ) + (μN.prod μH) (Set.univ ×ˢ Hᶜ) := measure_union_le _ _
      _ = 0 := by
          rw [Measure.prod_prod, Measure.prod_prod, hNc, hHcc]
          simp
  · intro s hs
    obtain ⟨n₀, hn₀, h₀, hh₀, rfl⟩ := hdec s hs
    apply Measure.ext_of_lintegral
    intro f hf
    exact (lintegral_map hf (measurable_const_mul _)).trans
      ((key (fun a => f (n₀ * h₀ * a)) (hf.comp (measurable_const_mul _))).trans
        ((lint_left hn₀ hh₀ hNl hHl hconj f hf).trans (key f hf).symm))
  · intro s hs
    obtain ⟨n₀, hn₀, h₀, hh₀, rfl⟩ := hdec s hs
    apply Measure.ext_of_lintegral
    intro f hf
    exact (lintegral_map hf (measurable_mul_const _)).trans
      ((key (fun a => f (a * (n₀ * h₀))) (hf.comp (measurable_mul_const _))).trans
        ((lint_right hn₀ hh₀ hNr hHr hnorm hHcc f hf).trans (key f hf).symm))
  · apply Measure.ext_of_lintegral
    intro f hf
    exact (lintegral_map hf measurable_inv).trans
      ((key (fun a => f a⁻¹) (hf.comp measurable_inv)).trans
        ((lint_inv hNi hHi hconj hHinv hHcc f hf).trans (key f hf).symm))
end Formalism.L2.S.Pv.HaarSubS
