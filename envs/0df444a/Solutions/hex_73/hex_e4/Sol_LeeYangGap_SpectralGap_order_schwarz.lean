-- Prove2me | solution 1 for LeeYangGap.SpectralGap.order_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:13:55.163711+00:00
-- url     : https://prove2.me/submissions/7bdc4240-1c02-49e8-a868-dc65f88d1d07

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

open Filter Topology Metric in
theorem solution (g ρ : ℂ → ℂ) (R r C : ℝ) (d : ℕ)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hρ : DifferentiableOn ℂ ρ (Metric.ball 0 R))
    (hg0 : g 0 = 0)
    (hexp : ∀ z ∈ Metric.ball (0 : ℂ) R, Complex.exp (g z) = 1 + z ^ d * ρ z)
    (hr1 : 1 ≤ r) (hrR : r < R) (hC : ∀ z : ℂ, ‖z‖ = r → ‖g z‖ ≤ C) :
    ‖g 1‖ ≤ C / r ^ d := by
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  set r' : ℝ := (r + R) / 2 with hr'
  have hrr' : r < r' := by rw [hr']; linarith
  have hr'R : r' < R := by rw [hr']; linarith
  have hcl : closedBall (0 : ℂ) r' ⊆ ball 0 R := closedBall_subset_ball hr'R
  -- global bound of g on closedBall r'
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : ℂ) r').exists_bound_of_continuousOn
    (hg.continuousOn.mono hcl)
  -- local bounds near 0
  have hgc : ContinuousAt g 0 := hg.continuousOn.continuousAt (ball_mem_nhds 0 hR0)
  have hρc : ContinuousAt ρ 0 := hρ.continuousOn.continuousAt (ball_mem_nhds 0 hR0)
  have e1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖g z‖ ≤ 1 / 2 := by
    have := hgc.eventually (closedBall_mem_nhds (g 0) (by norm_num : (0:ℝ) < 1 / 2))
    filter_upwards [this] with z hz
    rw [dist_eq_norm, hg0, sub_zero] at hz; exact hz
  have e2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖ρ z‖ ≤ ‖ρ 0‖ + 1 := by
    have := hρc.eventually (closedBall_mem_nhds (ρ 0) (by norm_num : (0:ℝ) < 1))
    filter_upwards [this] with z hz
    rw [dist_eq_norm] at hz
    linarith [norm_le_norm_sub_add (ρ z) (ρ 0)]
  obtain ⟨η, hη, hηP⟩ := Metric.eventually_nhds_iff.mp (e1.and e2)
  have hloc : ∀ z : ℂ, z ≠ 0 → ‖z‖ < η → z ∈ ball (0 : ℂ) R →
      ‖g z / z ^ d‖ ≤ 2 * (‖ρ 0‖ + 1) := by
    intro z hz0 hzη hzR
    have hd : dist z 0 < η := by rw [dist_zero_right]; exact hzη
    obtain ⟨h1, h2⟩ := hηP hd
    have hw1 : ‖g z‖ ≤ 1 := by linarith
    have hq := Complex.norm_exp_sub_one_sub_id_le hw1
    have hsq : ‖g z‖ ^ 2 ≤ ‖g z‖ / 2 := by
      have := norm_nonneg (g z); nlinarith
    have hlow : ‖g z‖ ≤ 2 * ‖Complex.exp (g z) - 1‖ := by
      have := norm_sub_le (Complex.exp (g z) - 1) (Complex.exp (g z) - 1 - g z)
      have heq : Complex.exp (g z) - 1 - (Complex.exp (g z) - 1 - g z) = g z := by ring
      rw [heq] at this; linarith
    rw [hexp z hzR, add_sub_cancel_left, norm_mul, norm_pow] at hlow
    have hzpos : 0 < ‖z‖ ^ d := pow_pos (norm_pos_iff.mpr hz0) d
    rw [norm_div, norm_pow, div_le_iff₀ hzpos]
    nlinarith [norm_nonneg (ρ z)]
  -- the quotient
  set f : ℂ → ℂ := fun z => g z / z ^ d with hf
  have hdiff : DifferentiableOn ℂ f (ball (0 : ℂ) r' \ {0}) := by
    apply DifferentiableOn.div
    · exact hg.mono (fun z hz => hcl (ball_subset_closedBall hz.1))
    · exact (differentiable_id.pow d).differentiableOn
    · intro z hz; exact pow_ne_zero _ hz.2
  have hbdd : BddAbove (norm ∘ f '' (ball (0 : ℂ) r' \ {0})) := by
    refine ⟨max (2 * (‖ρ 0‖ + 1)) (G / η ^ d), ?_⟩
    rintro _ ⟨z, ⟨hzb, hz0⟩, rfl⟩
    have hz0' : z ≠ 0 := hz0
    have hzR : z ∈ ball (0 : ℂ) R := hcl (ball_subset_closedBall hzb)
    by_cases hzη : ‖z‖ < η
    · exact le_trans (hloc z hz0' hzη hzR) (le_max_left _ _)
    · push Not at hzη
      apply le_trans _ (le_max_right _ _)
      simp only [Function.comp, hf, norm_div, norm_pow]
      have hGz := hG z (ball_subset_closedBall hzb)
      have hηd : 0 < η ^ d := pow_pos hη d
      rw [div_le_div_iff₀ (pow_pos (lt_of_lt_of_le hη hzη) d) hηd]
      have hG0 : 0 ≤ G := le_trans (norm_nonneg _) hGz
      have : η ^ d ≤ ‖z‖ ^ d := pow_le_pow_left₀ hη.le hzη d
      nlinarith
  have hh := Complex.differentiableOn_update_limUnder_of_bddAbove
    (ball_mem_nhds (0 : ℂ) (by linarith : (0:ℝ) < r')) hdiff hbdd
  set hfun := Function.update f 0 (limUnder (𝓝[≠] (0 : ℂ)) f)
  have hdcl : DiffContOnCl ℂ hfun (ball (0 : ℂ) r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 hr0.ne']
    exact hh.mono (closedBall_subset_ball hrr')
  have hbd : ∀ z ∈ frontier (ball (0 : ℂ) r), ‖hfun z‖ ≤ C / r ^ d := by
    intro z hz
    rw [frontier_ball 0 hr0.ne', mem_sphere, dist_zero_right] at hz
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
    simp only [hfun, Function.update_of_ne hz0, hf, norm_div, norm_pow, hz]
    exact div_le_div_of_nonneg_right (hC z hz) (pow_nonneg hr0.le d)
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdcl hbd
    (by rw [closure_ball 0 hr0.ne', mem_closedBall, dist_zero_right, norm_one]; exact hr1)
  simpa [hfun, Function.update_of_ne one_ne_zero, hf] using h1
