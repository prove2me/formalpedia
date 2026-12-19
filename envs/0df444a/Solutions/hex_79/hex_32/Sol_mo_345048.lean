-- Prove2me | solution 1 for mo_345048
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T13:43:04.781398+00:00
-- url     : https://prove2.me/submissions/15afe1c1-861a-43fa-8233-13a549091feb

import Mathlib
set_option autoImplicit false

namespace N9

theorem key (a b : ℂ → ℂ) (ha : DifferentiableOn ℂ a {z : ℂ | 0 < z.im})
    (hb : DifferentiableOn ℂ b {z : ℂ | 0 < z.im})
    (hn : ∀ z : ℂ, 0 < z.im → ‖a z‖ = ‖b z‖)
    (hz : ∃ z : ℂ, 0 < z.im ∧ b z ≠ 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z : ℂ, 0 < z.im → a z = c * b z := by
  obtain ⟨z0, hz0, hbz0⟩ := hz
  set H : Set ℂ := {z : ℂ | 0 < z.im} with hH
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hHc : IsPreconnected H := (convex_halfSpace_im_gt (0:ℝ)).isPreconnected
  have hS : IsOpen (H ∩ {z | b z ≠ 0}) := by
    have : ContinuousOn b H := hb.continuousOn
    have := this.isOpen_inter_preimage hHo (isOpen_ne : IsOpen ({0}ᶜ : Set ℂ))
    simpa [Set.preimage, Set.inter_comm] using this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS z0 ⟨hz0, hbz0⟩
  have hbH : ∀ z ∈ Metric.ball z0 ε, 0 < z.im ∧ b z ≠ 0 := fun z hz => hball hz
  have hg : DifferentiableOn ℂ (fun z => a z / b z) (Metric.ball z0 ε) := by
    intro z hz
    have h1 := hbH z hz
    have hzH : z ∈ H := h1.1
    exact ((ha z hzH).differentiableAt (hHo.mem_nhds hzH)).differentiableWithinAt.div
      ((hb z hzH).differentiableAt (hHo.mem_nhds hzH)).differentiableWithinAt h1.2
  have hnorm : ∀ z ∈ Metric.ball z0 ε, ‖a z / b z‖ = 1 := by
    intro z hz
    have h1 := hbH z hz
    rw [norm_div, hn z h1.1]
    exact div_self (norm_ne_zero_iff.mpr h1.2)
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (Metric.isPreconnected_ball) Metric.isOpen_ball hg (Metric.mem_ball_self hε)
    (by
      intro z hz
      simp only [Function.comp, Set.mem_ofPred_eq]
      rw [hnorm z hz, hnorm z0 (Metric.mem_ball_self hε)])
  refine ⟨a z0 / b z0, ?_, ?_⟩
  · rw [norm_div, hn z0 hz0]; exact div_self (norm_ne_zero_iff.mpr hbz0)
  · have hev : a =ᶠ[nhds z0] fun z => (a z0 / b z0) * b z := by
      filter_upwards [Metric.ball_mem_nhds z0 hε] with z hz
      have h1 := hbH z hz
      have := hconst hz
      simp only [Function.const] at this
      field_simp [h1.2] at this ⊢
      linear_combination this
    have han : AnalyticOnNhd ℂ a H := ha.analyticOnNhd hHo
    have hbn : AnalyticOnNhd ℂ (fun z => (a z0 / b z0) * b z) H :=
      (analyticOnNhd_const.mul (hb.analyticOnNhd hHo))
    intro z hz
    exact han.eqOn_of_preconnected_of_eventuallyEq hbn hHc hz0 hev hz

theorem main : ∀ (k : ℝ) (Z : ℂ → ℝ) (f : ℂ → ℂ),
    DifferentiableOn ℂ f {z : ℂ | 0 < z.im} →
    (∃ z : ℂ, 0 < z.im ∧ f z ≠ 0) →
    (∀ z : ℂ, 0 < z.im → Z z = ‖f z‖ ^ 2) →
    (∀ z : ℂ, 0 < z.im → Z (z + 1) = Z z) →
    (∀ z : ℂ, 0 < z.im → Z (-1 / z) = ‖z‖ ^ k * Z z) →
    ∃ c₁ c₂ : ℂ, ‖c₁‖ = 1 ∧ ‖c₂‖ = 1 ∧
      ∀ z : ℂ, 0 < z.im →
        f (z + 1) = c₁ * f z ∧ f (-1 / z) = c₂ * z ^ ((k / 2 : ℝ) : ℂ) * f z := by
  intro k Z f hf hnz hZ hT hS
  obtain ⟨z0, hz0, hfz0⟩ := hnz
  have him1 : ∀ z : ℂ, 0 < z.im → 0 < (z + 1).im := fun z hz => by simpa using hz
  have himS : ∀ z : ℂ, 0 < z.im → 0 < (-1 / z).im := by
    intro z hz
    have : (-1 / z) = -(z⁻¹) := by ring
    rw [this, Complex.neg_im, Complex.inv_im]
    have : 0 < Complex.normSq z := Complex.normSq_pos.mpr (by rintro rfl; simp at hz)
    have : 0 < z.im / Complex.normSq z := div_pos hz this
    linarith [show -z.im / Complex.normSq z = -(z.im / Complex.normSq z) by ring]
  have hsq : ∀ x y : ℂ, ‖x‖ ^ 2 = ‖y‖ ^ 2 → ‖x‖ = ‖y‖ := fun x y h =>
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h
  -- first
  have hA : DifferentiableOn ℂ (fun z => f (z + 1)) {z : ℂ | 0 < z.im} :=
    hf.comp (differentiableOn_id.add_const 1) (fun z hz => him1 z hz)
  obtain ⟨c₁, hc₁, h₁⟩ := key (fun z => f (z + 1)) f hA hf
    (fun z hz => hsq _ _ (by rw [← hZ _ (him1 z hz), ← hZ z hz]; exact hT z hz))
    ⟨z0, hz0, hfz0⟩
  -- second
  have hB : DifferentiableOn ℂ (fun z => f (-1 / z)) {z : ℂ | 0 < z.im} := by
    refine hf.comp ?_ (fun z hz => himS z hz)
    intro z hz
    have hz0' : z ≠ 0 := by rintro rfl; simp at hz
    exact (differentiableAt_const _ |>.div differentiableAt_id hz0').differentiableWithinAt
  have hp : DifferentiableOn ℂ (fun z : ℂ => z ^ ((k / 2 : ℝ) : ℂ)) {z : ℂ | 0 < z.im} := by
    intro z hz
    have : z ∈ Complex.slitPlane := Or.inr (ne_of_gt hz)
    exact (differentiableAt_id.cpow_const (c := ((k / 2 : ℝ) : ℂ)) this).differentiableWithinAt
  have hpn : ∀ z : ℂ, 0 < z.im → ‖z ^ ((k / 2 : ℝ) : ℂ)‖ = ‖z‖ ^ (k / 2) := by
    intro z hz
    exact Complex.norm_cpow_real z (k / 2)
  have hpk : ∀ z : ℂ, 0 < z.im → (‖z‖ ^ (k / 2)) ^ 2 = ‖z‖ ^ k := by
    intro z _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have hpne : ∀ z : ℂ, 0 < z.im → z ^ ((k / 2 : ℝ) : ℂ) ≠ 0 := by
    intro z hz
    rw [← norm_pos_iff, hpn z hz]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (by rintro rfl; simp at hz)) _
  obtain ⟨c₂, hc₂, h₂⟩ := key (fun z => f (-1 / z)) (fun z => z ^ ((k / 2 : ℝ) : ℂ) * f z) hB
    (hp.mul hf)
    (fun z hz => by
      apply hsq
      rw [← hZ _ (himS z hz), hS z hz, hZ z hz, norm_mul, mul_pow, hpn z hz, hpk z hz])
    ⟨z0, hz0, mul_ne_zero (hpne z0 hz0) hfz0⟩
  refine ⟨c₁, c₂, hc₁, hc₂, fun z hz => ⟨h₁ z hz, ?_⟩⟩
  have := h₂ z hz
  rw [this]; ring

end N9

theorem solution : ∀ (k : ℝ) (Z : ℂ → ℝ) (f : ℂ → ℂ),
    DifferentiableOn ℂ f {z : ℂ | 0 < z.im} →
    (∃ z : ℂ, 0 < z.im ∧ f z ≠ 0) →
    (∀ z : ℂ, 0 < z.im → Z z = ‖f z‖ ^ 2) →
    (∀ z : ℂ, 0 < z.im → Z (z + 1) = Z z) →
    (∀ z : ℂ, 0 < z.im → Z (-1 / z) = ‖z‖ ^ k * Z z) →
    ∃ c₁ c₂ : ℂ, ‖c₁‖ = 1 ∧ ‖c₂‖ = 1 ∧
      ∀ z : ℂ, 0 < z.im →
        f (z + 1) = c₁ * f z ∧ f (-1 / z) = c₂ * z ^ ((k / 2 : ℝ) : ℂ) * f z :=
  N9.main
