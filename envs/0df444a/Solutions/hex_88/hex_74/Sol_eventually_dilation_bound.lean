-- Prove2me | solution 1 for eventually_dilation_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:19:34.676372+00:00
-- url     : https://prove2.me/submissions/ba06a2b8-bc6b-47fd-b6d2-40b218e92984

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_ff.hex_7a.Thm_deriv_ne_zero_of_injOn

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 1 < t) :
    ∃ δ > 0, ∀ s, r ≤ s → s < r + δ → s ≤ 1 → ∀ ζ ∈ ball (0 : ℂ) r,
      (s / r) ^ 2 * ‖deriv F (((s / r : ℝ) : ℂ) * ζ)‖ ^ 2 ≤ t * ‖deriv F ζ‖ ^ 2 := by
  have hcont : ContinuousOn (deriv F) (closedBall 0 1) :=
    (hF.deriv hU).continuousOn.mono hDU
  obtain ⟨ζ₀, hζ₀, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hcont.norm
  set m := ‖deriv F ζ₀‖ with hm
  have hm0 : 0 < m := norm_pos_iff.2 (deriv_ne_zero_of_injOn hU hF hinj (hDU hζ₀))
  set ρ := Real.sqrt (Real.sqrt t) with hρ
  have ht0 : 0 ≤ t := by linarith
  have hsq1 : 1 < Real.sqrt t := by rw [Real.lt_sqrt zero_le_one]; simpa using ht
  have hρ1 : 1 < ρ := by rw [hρ, Real.lt_sqrt zero_le_one]; simpa using hsq1
  have hρ2 : ρ ^ 2 = Real.sqrt t := Real.sq_sqrt (Real.sqrt_nonneg _)
  have ht2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
  obtain ⟨δ₁, hδ₁, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hcont) (m * (ρ - 1))
    (by nlinarith)
  refine ⟨min δ₁ (r * (ρ - 1)), lt_min hδ₁ (by nlinarith), ?_⟩
  intro s hrs hsδ hs1 ζ hζ
  have hsδ₁ : s < r + δ₁ := hsδ.trans_le (by linarith [min_le_left δ₁ (r * (ρ - 1))])
  have hsρ : s < r + r * (ρ - 1) := hsδ.trans_le (by linarith [min_le_right δ₁ (r * (ρ - 1))])
  set c := s / r with hc
  have hc1 : 1 ≤ c := by rw [hc, le_div_iff₀ hr]; linarith
  have hcρ : c ≤ ρ := by rw [hc, div_le_iff₀ hr]; nlinarith
  have hζn : ‖ζ‖ < r := by simpa using hζ
  have hcs : c * r = s := by rw [hc]; field_simp
  have hnorm : ‖((c : ℝ) : ℂ) * ζ‖ = c * ‖ζ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hζ1 : ζ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]; linarith
  have hcζ1 : ((c : ℝ) : ℂ) * ζ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, hnorm]; nlinarith [norm_nonneg ζ]
  have hdist : dist (((c : ℝ) : ℂ) * ζ) ζ < δ₁ := by
    rw [dist_eq_norm, show ((c : ℝ) : ℂ) * ζ - ζ = ((c - 1 : ℝ) : ℂ) * ζ by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg ζ]
  have h1 := hunif _ hcζ1 _ hζ1 hdist
  rw [dist_eq_norm] at h1
  have hmle : m ≤ ‖deriv F ζ‖ := hmin hζ1
  have h2 : ‖deriv F (((c : ℝ) : ℂ) * ζ)‖ ≤ ρ * ‖deriv F ζ‖ := by
    have := norm_le_norm_add_norm_sub' (deriv F (((c : ℝ) : ℂ) * ζ)) (deriv F ζ)
    have h3 : ‖deriv F (((c : ℝ) : ℂ) * ζ) - deriv F ζ‖ ≤ (ρ - 1) * ‖deriv F ζ‖ := by
      nlinarith
    linarith
  have h0 : 0 ≤ ‖deriv F (((c : ℝ) : ℂ) * ζ)‖ := norm_nonneg _
  have h4 : c ^ 2 * ‖deriv F (((c : ℝ) : ℂ) * ζ)‖ ^ 2 ≤ ρ ^ 2 * (ρ ^ 2 * ‖deriv F ζ‖ ^ 2) := by
    have := pow_le_pow_left₀ h0 h2 2
    have h5 : c ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by linarith) hcρ 2
    calc c ^ 2 * ‖deriv F (((c : ℝ) : ℂ) * ζ)‖ ^ 2 ≤ ρ ^ 2 * (ρ * ‖deriv F ζ‖) ^ 2 := by
          gcongr
      _ = _ := by ring
  calc c ^ 2 * ‖deriv F (((c : ℝ) : ℂ) * ζ)‖ ^ 2 ≤ ρ ^ 2 * (ρ ^ 2 * ‖deriv F ζ‖ ^ 2) := h4
    _ = t * ‖deriv F ζ‖ ^ 2 := by rw [← mul_assoc, ← sq, hρ2, ht2]
