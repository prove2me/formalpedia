-- Prove2me | solution 1 for Mata2024.Bridges.avoidingTailSupRulesOutPlateau
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:58:23.984356+00:00
-- url     : https://prove2.me/submissions/683dae1d-5ba3-49b9-b37c-ee9b779583b0

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (S : ℝ≥0→ℝ) (hS : ContinuousWithinAt S (Ici 0) 0)
    (h0 : S 0=0) (a : ℝ) (ha : 0<a)
    (hTail : ∀ r : ℚ, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      S s.toNNReal < a → S (s.toNNReal+(r:ℝ).toNNReal)≠a) :
    ¬ ∃ u v : ℝ≥0,u<v ∧ ∀ t∈Ioo u v,S t=a := by
  rintro ⟨u,v,huv,hPlateau⟩
  have hud : (u:ℝ)<(v:ℝ) := by exact_mod_cast huv
  obtain ⟨r,hru,hrv⟩ := exists_rat_btwn hud
  have hr0 : 0≤(r:ℝ) := u.coe_nonneg.trans hru.le
  let c : ℝ≥0 := (r:ℝ).toNNReal
  have hc : (c:ℝ)=(r:ℝ) := Real.coe_toNNReal _ hr0
  have hc1 : u < c := by rw [← NNReal.coe_lt_coe,hc]; exact hru
  have hC : ∀ᶠ t : ℝ≥0 in 𝓝[Ici (0:ℝ≥0)] 0, S t < a :=
    hS.tendsto.eventually (gt_mem_nhds (show S 0 < a by simpa only [h0] using ha))
  obtain ⟨e,he,hball⟩ := Metric.mem_nhdsWithin_iff.mp hC
  let d := min e ((v:ℝ)-(r:ℝ))
  have hd : 0 < d := lt_min he (sub_pos.mpr hrv)
  let μ := volume.restrict (Ioi (0:ℝ))
  have hnull : μ (Ioo (0:ℝ) d)=0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hTail r] with s hst
    intro hs
    have hs0 : 0 ≤ s := hs.1.le
    have hsE : s < e := hs.2.trans_le (min_le_left _ _)
    have hsmall : S s.toNNReal < a := hball ⟨by
      change dist s.toNNReal 0 < e
      rw [NNReal.dist_eq,NNReal.coe_zero,sub_zero,Real.coe_toNNReal _ hs0,abs_of_nonneg hs0]
      exact hsE,show 0 ≤ s.toNNReal from bot_le⟩
    have hsC : s+(r:ℝ) < v := by linarith [hs.2.trans_le (min_le_right e ((v:ℝ)-(r:ℝ)))]
    have hsB : s.toNNReal+c < v := by
      rw [← NNReal.coe_lt_coe,NNReal.coe_add,Real.coe_toNNReal _ hs0,hc]
      exact hsC
    exact hst hsmall (hPlateau _ ⟨hc1.trans_le (le_add_of_nonneg_left bot_le),hsB⟩)
  have heq : μ (Ioo (0:ℝ) d) = volume (Ioo (0:ℝ) d) := by
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr (fun x hx => hx.1)]
  rw [heq,Real.volume_Ioo,sub_zero] at hnull
  exact (ENNReal.ofReal_pos.mpr hd).ne' hnull
