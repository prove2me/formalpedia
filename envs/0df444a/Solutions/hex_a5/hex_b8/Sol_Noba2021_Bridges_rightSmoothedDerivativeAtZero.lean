-- Prove2me | solution 1 for Noba2021.Bridges.rightSmoothedDerivativeAtZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:09:51.893878+00:00
-- url     : https://prove2.me/submissions/505e45cd-5a38-49d0-860c-05944ed622ca

import Theorems.hex_f4.hex_fd.Thm_Noba2021_Bridges_positiveIntervalAverageDerivative
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (hw : Continuous w) (β : ℝ)
    (hβ : Tendsto (fun x : ℝ => (w x-w 0)/x) (𝓝[>] 0) (𝓝 β)) :
    Tendsto (fun ε : ℝ =>
      let A (f : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, f (y+s))/ε
      deriv (A (A (A w))) 0) (𝓝[>] 0) (𝓝 β) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have he : {z : ℝ | |(w z-w 0)/z-β|<η/24} ∈ 𝓝[>] 0 := by
    have H := (Metric.tendsto_nhds.mp hβ) (η/24) (by linarith)
    exact H.mono (fun _ hz => by simpa only [Real.dist_eq] using hz)
  obtain ⟨S,hS,hGood⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp hS
  have hlim : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < δ/7 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith))
  filter_upwards [hlim,self_mem_nhdsWithin] with ε hε hε₀
  have hp : (0:ℝ)<ε := hε₀
  let A (f : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, f (y+s))/ε
  let w₀ (x : ℝ) := w 0+β*x
  let C := η*ε/4
  have hApprox (z : ℝ) (hz : z∈Icc ε (6*ε)) : |w z-w₀ z|≤C := by
    have hzp : 0<z := hp.trans_le hz.1
    have hzδ : z<δ := by linarith [hz.2]
    have hball : z∈Metric.ball 0 δ := by
      rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hzp]
    have H := hGood ⟨hh hball,hzp⟩
    change |(w z-w 0)/z-β|<η/24 at H
    rw [show (w z-w 0)/z-β=(w z-w₀ z)/z by unfold w₀; field_simp [hzp.ne'] <;> ring,
      abs_div,abs_of_pos hzp] at H
    have hB := ((div_lt_iff₀ hzp).mp H).le
    exact hB.trans (by unfold C; nlinarith [mul_le_mul_of_nonneg_left hz.2 hη.le])
  have hOne (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (y : ℝ)
      (h : ∀ s∈Icc ε (2*ε), |f (y+s)-g (y+s)|≤C) : |A f y-A g y|≤C := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (C:=C) (a:=ε) (b:=2*ε) (f:=fun s => f (y+s)-g (y+s)) (fun s hs => by
        rw [uIoc_of_le (by linarith : ε≤2*ε)] at hs
        simpa only [Real.norm_eq_abs] using h s ⟨hs.1.le,hs.2⟩)
    have hfI : IntervalIntegrable (fun s => f (y+s)) volume ε (2*ε) :=
      (hf.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    have hgI : IntervalIntegrable (fun s => g (y+s)) volume ε (2*ε) :=
      (hg.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hfI hgI,
      Real.norm_eq_abs,show 2*ε-ε=ε by ring,abs_of_pos hp] at H
    change |(∫ s in ε..2*ε,f (y+s))/ε-(∫ s in ε..2*ε,g (y+s))/ε|≤C
    rw [← sub_div,abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using H)
  have hw₀ : Continuous w₀ := continuous_const.add (continuous_const.mul continuous_id)
  have hAc (f : ℝ → ℝ) (hf : Continuous f) : Continuous (A f) :=
    (Noba2021.Bridges.positiveIntervalAverageDerivative f ε hf).2.continuous
  have hA (y : ℝ) (hy : y∈Icc 0 (4*ε)) : |A w y-A w₀ y|≤C :=
    hOne w w₀ hw hw₀ y (fun s hs => hApprox _ ⟨by linarith [hy.1,hs.1],by linarith [hy.2,hs.2]⟩)
  have hAA (y : ℝ) (hy : y∈Icc 0 (2*ε)) : |A (A w) y-A (A w₀) y|≤C :=
    hOne (A w) (A w₀) (hAc _ hw) (hAc _ hw₀) y (fun s hs =>
      hA _ ⟨by linarith [hy.1,hs.1],by linarith [hy.2,hs.2]⟩)
  have hStep (f : ℝ → ℝ) (hf : Continuous f) (h : ∀ x, f (x+ε)-f x=β*ε) :
      ∀ x, A f (x+ε)-A f x=β*ε := by
    intro x
    unfold A
    have hfI : IntervalIntegrable (fun s => f (x+ε+s)) volume ε (2*ε) :=
      (hf.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    have hfJ : IntervalIntegrable (fun s => f (x+s)) volume ε (2*ε) :=
      (hf.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    rw [← sub_div,← intervalIntegral.integral_sub hfI hfJ]
    simp_rw [show ∀ s : ℝ, f (x+ε+s)-f (x+s)=β*ε by intro s; rw [add_right_comm,h]]
    rw [intervalIntegral.integral_const,smul_eq_mul,show 2*ε-ε=ε by ring]
    field_simp [hp.ne']
  have hWstep (x : ℝ) : w₀ (x+ε)-w₀ x=β*ε := by unfold w₀; ring
  have hB := hStep (A w₀) (hAc _ hw₀) (hStep w₀ hw₀ hWstep) ε
  rw [show ε+ε=2*ε by ring] at hB
  have hD := ((Noba2021.Bridges.positiveIntervalAverageDerivative (A (A w)) ε
    (hAc _ (hAc _ hw))).1 0).deriv
  simp only [zero_add] at hD
  change dist (deriv (A (A (A w))) 0) β < η
  rw [Real.dist_eq,hD,show (A (A w) (2*ε)-A (A w) ε)/ε-β =
      ((A (A w) (2*ε)-A (A w₀) (2*ε))-(A (A w) ε-A (A w₀) ε))/ε by
        field_simp [hp.ne']; linarith [hB],
    abs_div,abs_of_pos hp]
  apply (div_lt_iff₀ hp).mpr
  have h := abs_sub_le (A (A w) (2*ε)-A (A w₀) (2*ε)) 0 (A (A w) ε-A (A w₀) ε)
  simp only [sub_zero,zero_sub,abs_neg] at h
  have h' := h.trans (add_le_add (hAA _ ⟨by positivity,le_rfl⟩) (hAA _ ⟨hp.le,by linarith⟩))
  unfold C at h'
  nlinarith
