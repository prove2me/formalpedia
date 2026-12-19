-- Prove2me | solution 1 for IncentInfoAcq.cutoff_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:23:24.575483+00:00
-- url     : https://prove2.me/submissions/ad764495-ff8b-4ba7-ad01-b8ea6dc48cbe

import Theorems.hex_c1.hex_74.Thm_IncentInfoAcq_cutoff_truthful
import Theorems.hex_d7.hex_8b.Thm_IncentInfoAcq_etaInv_finite
open IncentInfoAcq Set Filter Topology MeasureTheory
private lemma cdf_deriv (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (x : ℝ) :
    HasDerivAt (cdf ϕ) (ϕ x) x := by
  have hc := hϕ.1.continuous
  have hi := hϕ.2.2.1
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const (cdf ϕ 0)
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  exact (sub_add_cancel _ _).symm

private lemma unimodal {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (ha : IncreasingElasticityAbove ϕ 1) :
    MonotoneOn (fun z => z * ϕ z) (Icc 0 (etaInv ϕ 1)) ∧
    AntitoneOn (fun z => z * ϕ z) (Ici (etaInv ϕ 1)) := by
  obtain ⟨_,⟨w,hw,hew⟩,hp⟩ := etaInv_finite ϕ hϕ
  let A := {x : ℝ | 0 ≤ x ∧ ((1:ℝ):EReal) < eta ϕ x}
  have hne : A.Nonempty := ⟨w,hw.le,by simpa using hew⟩
  have hlow : BddBelow A := ⟨0,fun _ h => h.1⟩
  have hd (z : ℝ) : HasDerivAt (fun z => z * ϕ z) (ϕ z + z * deriv ϕ z) z := by
    simpa [Pi.mul_def] using (hasDerivAt_id' z).mul ((hϕ.1.differentiable one_ne_zero) z).hasDerivAt
  have hdiff : Differentiable ℝ (fun z => z * ϕ z) := fun z => (hd z).differentiableAt
  constructor
  · apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hdiff.continuous.continuousOn hdiff.differentiableOn
    intro z hz
    rw [interior_Icc] at hz
    have hη : eta ϕ z ≤ ((1:ℝ):EReal) := by
      by_contra! h
      exact hz.2.not_ge (csInf_le hlow (show z ∈ A from ⟨hz.1.le,h⟩))
    have hpos : 0 < ϕ z := by
      refine (hϕ.2.1 z).lt_of_ne fun h => ?_
      rw [eta,if_pos h.symm] at hη
      exact (EReal.coe_lt_top 1).not_ge hη
    rw [eta,if_neg hpos.ne',EReal.coe_le_coe_iff,etaReal,div_le_iff₀ hpos] at hη
    rw [(hd z).deriv]
    linarith
  · apply antitoneOn_of_deriv_nonpos (convex_Ici _) hdiff.continuous.continuousOn hdiff.differentiableOn
    intro z hz
    rw [interior_Ici] at hz
    obtain ⟨x,hx,hxz⟩ := exists_lt_of_csInf_lt hne (show sInf A < z from hz)
    have hxpos : 0 < x := hp.trans_le (csInf_le hlow hx)
    have hη := ha hxpos (hxpos.trans hxz) hxz.le
    change max (eta ϕ x) ((1:ℝ):EReal) ≤ max (eta ϕ z) ((1:ℝ):EReal) at hη
    have hηz := (lt_max_iff.mp (hx.2.trans_le ((le_max_left ..).trans hη))).resolve_right (lt_irrefl _)
    rw [(hd z).deriv]
    rcases (hϕ.2.1 z).eq_or_lt with h|h
    · have hmin : IsLocalMin ϕ z := Eventually.of_forall fun y => h ▸ hϕ.2.1 y
      simp [← h,hmin.deriv_eq_zero]
    · rw [eta,if_neg h.ne',EReal.coe_lt_coe_iff,etaReal,lt_div_iff₀ h] at hηz
      linarith

theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (ha : IncreasingElasticityAbove ϕ 1)
    (a b u v : ℝ) (ha0 : 0 ≤ a) (hab : a ≤ b) (hu : 0 ≤ u) (huv : u ≤ v) :
    (v*b ≤ etaInv ϕ 1 →
      E ϕ u (cutoff b) - E ϕ u (cutoff a) ≤ E ϕ v (cutoff b) - E ϕ v (cutoff a)) ∧
    (etaInv ϕ 1 ≤ u*a →
      E ϕ v (cutoff b) - E ϕ v (cutoff a) ≤ E ϕ u (cutoff b) - E ϕ u (cutoff a)) := by
  let F (d : ℝ) := 2 * cdf ϕ (v*d) - 2 * cdf ϕ (u*d)
  have hd (d : ℝ) : HasDerivAt F (2 * (ϕ (v*d)*v) - 2 * (ϕ (u*d)*u)) d := by
    have hh (x : ℝ) := ((cdf_deriv ϕ hϕ (x*d)).comp d ((hasDerivAt_id' d).const_mul x)).const_mul 2
    simpa [F,Function.comp_def,Pi.sub_def] using (hh v).sub (hh u)
  have hf : Differentiable ℝ F := fun d => (hd d).differentiableAt
  obtain ⟨hm,hn⟩ := unimodal hϕ ha
  rw [(cutoff_truthful ϕ hϕ b u (ha0.trans hab) hu).2,
    (cutoff_truthful ϕ hϕ a u ha0 hu).2,
    (cutoff_truthful ϕ hϕ b v (ha0.trans hab) (hu.trans huv)).2,
    (cutoff_truthful ϕ hϕ a v ha0 (hu.trans huv)).2]
  constructor
  · intro h
    have hm' : MonotoneOn F (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hf.continuous.continuousOn hf.differentiableOn
      intro d hd'
      rw [interior_Icc] at hd'
      have hd0 := ha0.trans_lt hd'.1
      have h1 := mul_le_mul_of_nonneg_right huv hd0.le
      have h2 := (mul_le_mul_of_nonneg_left hd'.2.le (hu.trans huv)).trans h
      have hh := hm ⟨mul_nonneg hu hd0.le,h1.trans h2⟩ ⟨mul_nonneg (hu.trans huv) hd0.le,h2⟩ h1
      dsimp at hh
      rw [(hd d).deriv]
      have hcmp : d * (u * ϕ (u*d)) ≤ d * (v * ϕ (v*d)) := by linarith only [hh]
      linarith [le_of_mul_le_mul_left hcmp hd0]
    have hh := hm' (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    dsimp [F] at hh
    linarith
  · intro h
    have hn' : AntitoneOn F (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc ..) hf.continuous.continuousOn hf.differentiableOn
      intro d hd'
      rw [interior_Icc] at hd'
      have hd0 := ha0.trans_lt hd'.1
      have h1 := mul_le_mul_of_nonneg_right huv hd0.le
      have h2 := h.trans (mul_le_mul_of_nonneg_left hd'.1.le hu)
      have hh := hn h2 (h2.trans h1) h1
      dsimp at hh
      rw [(hd d).deriv]
      have hcmp : d * (v * ϕ (v*d)) ≤ d * (u * ϕ (u*d)) := by linarith only [hh]
      linarith [le_of_mul_le_mul_left hcmp hd0]
    have hh := hn' (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    dsimp [F] at hh
    linarith
