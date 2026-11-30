-- Prove2me | solution 1 for GlobalTheory.GaugeConst.exists_limit_of_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:20:45.376654+00:00
-- url     : https://prove2.me/submissions/0a84bc74-1876-4369-b6cf-037a9c9563e5

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMatExp
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
import Theorems.hex_c1.hex_8e.Thm_GlobalTheory_GaugeConst_tendsto_of_squeeze
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_12.hex_b2.Thm_GlobalTheory_CompactDualExists_exists_density_of_chart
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.GaugeConst
namespace GlobalTheory.GaugeConst
theorem _root_.solution (V M G : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (e : V → G) (m : G → M) (ι : V →ₗᵢ[ℝ] M) (L : G → M →L[ℝ] M) (he : Continuous e)
    (h0 : e 0 = 1) (hd : HasStrictFDerivAt (fun x => m (e x)) ι.toContinuousLinearMap 0)
    (hL : ContinuousAt L 1) (hL1 : L 1 = ContinuousLinearMap.id ℝ M)
    (hm : ∀ g h, m (g * h) = L g (m h)) (hn : ∀ r : ℝ, 0 < r → e '' ball 0 r ∈ 𝓝 (1 : G))
    (hi : IsInducing m) :
    ∃ A : ℝ, 0 < A ∧ Tendsto (fun r : ℝ => (μ {g | ‖m g - m 1‖ ≤ r}).toReal / r ^ Module.finrank ℝ V)
      (𝓝[>] 0) (𝓝 A) := by
  borelize V
  haveI : ProperSpace V := FiniteDimensional.proper_real V
  set lam : Measure V := Measure.addHaar
  obtain ⟨c, hc0, hct, hc⟩ := GlobalTheory.CompactDualExists.exists_density_of_chart V M G lam μ e m ι L he h0 hd
    hL hL1 hm hn
  have hb0 : 0 < (lam (ball 0 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos lam 0 one_pos).ne' measure_ball_lt_top.ne
  have hfin : ∀ r : ℝ, μ (e '' ball 0 r) ≠ ⊤ := fun r =>
    (lt_of_le_of_lt (measure_mono (Set.image_mono ball_subset_closedBall))
      ((isCompact_closedBall (0 : V) r).image he).measure_lt_top).ne
  refine ⟨c.toReal * (lam (ball 0 1)).toReal, mul_pos (ENNReal.toReal_pos hc0 hct) hb0,
    tendsto_of_squeeze (h := fun r => (μ (e '' ball 0 r)).toReal) ?_ ?_⟩
  · refine (((ENNReal.tendsto_toReal hct).comp hc).mul_const _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : (0 : ℝ) < r := hr
    simp only [Function.comp]
    rw [Measure.addHaar_ball_of_pos lam 0 hr', ENNReal.toReal_div, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    field_simp
  · intro κ hκ
    have hκ0 : 0 < κ := by linarith
    have hη : 0 < (1 - κ⁻¹) / 2 := by
      have := inv_lt_one_of_one_lt₀ hκ
      linarith
    have h1 := hd.hasFDerivAt.isLittleO.def hη
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    have h3 : ∀ x : V, ‖x‖ < δ → |‖m (e x) - m 1‖ - ‖x‖| ≤ (1 - κ⁻¹) / 2 * ‖x‖ := by
      intro x hx
      have h4 := @h2 x (by simpa using hx)
      simp only [h0, sub_zero, LinearIsometry.coe_toContinuousLinearMap] at h4
      have h5 := abs_norm_sub_norm_le (m (e x) - m 1) (ι x)
      rw [ι.norm_map] at h5
      exact h5.trans h4
    have h6 := hn δ hδ
    rw [hi.nhds_eq_comap, mem_comap] at h6
    obtain ⟨t, ht, hts⟩ := h6
    obtain ⟨ρ, hρ, hρt⟩ := nhds_basis_closedBall.mem_iff.1 ht
    have hk1 : κ⁻¹ * κ = 1 := inv_mul_cancel₀ hκ0.ne'
    have hk2 : 0 < κ⁻¹ := inv_pos.2 hκ0
    have hk3 : κ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hκ
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hρ)] with r hr
    obtain ⟨hr0, hr⟩ := hr
    rw [lt_min_iff] at hr
    have s2 : {g | ‖m g - m 1‖ ≤ r} ⊆ e '' ball 0 (κ * r) := by
      intro g hg
      have hg' : ‖m g - m 1‖ ≤ r := hg
      obtain ⟨x, hx, rfl⟩ := hts (hρt (mem_closedBall_iff_norm.2 (hg'.trans hr.2.le)))
      refine ⟨x, ?_, rfl⟩
      rw [mem_ball_zero_iff] at hx ⊢
      have h7 := (abs_le.1 (h3 x hx)).1
      have h8 : (1 + κ⁻¹) / 2 * ‖x‖ ≤ r := by linarith
      by_contra h9
      push Not at h9
      have h10 : (1 + κ⁻¹) / 2 * (κ * r) ≤ (1 + κ⁻¹) / 2 * ‖x‖ := by gcongr
      have h11 : (1 + κ⁻¹) / 2 * (κ * r) = (κ + 1) / 2 * r := by field_simp
      nlinarith
    have s1 : e '' ball 0 (κ⁻¹ * r) ⊆ {g | ‖m g - m 1‖ ≤ r} := by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_ball_zero_iff] at hx
      have h7 := (abs_le.1 (h3 x (by nlinarith [hr.1]))).2
      have h8 : ‖m (e x) - m 1‖ ≤ (3 - κ⁻¹) / 2 * ‖x‖ := by linarith
      have h9 : (3 - κ⁻¹) / 2 * ‖x‖ ≤ (3 - κ⁻¹) / 2 * (κ⁻¹ * r) :=
        mul_le_mul_of_nonneg_left hx.le (by linarith)
      have h10 : (3 - κ⁻¹) / 2 * κ⁻¹ ≤ 1 := by nlinarith
      change ‖m (e x) - m 1‖ ≤ r
      nlinarith
    exact ⟨ENNReal.toReal_mono (ne_top_of_le_ne_top (hfin _) (measure_mono s2)) (measure_mono s1),
      ENNReal.toReal_mono (hfin _) (measure_mono s2)⟩
end GlobalTheory.GaugeConst
