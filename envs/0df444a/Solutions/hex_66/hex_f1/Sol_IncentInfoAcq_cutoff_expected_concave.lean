-- Prove2me | solution 1 for IncentInfoAcq.cutoff_expected_concave
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:46:14.205257+00:00
-- url     : https://prove2.me/submissions/958db6cc-6a66-42bd-a754-567308924ba2

import Mathlib
import Definitions.hex_97.hex_66.Def_IncentInfoAcq_Implementation
import Theorems.hex_c1.hex_74.Thm_IncentInfoAcq_cutoff_truthful

open MeasureTheory Set Filter Topology

namespace IncentInfoAcq

lemma M1_cdf_hasDerivAt {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (x : ℝ) :
    HasDerivAt (cdf ϕ) (ϕ x) x := by
  have hc := hϕ.1.continuous
  have hi := hϕ.2.2.1
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const (cdf ϕ 0)
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  exact (sub_add_cancel _ _).symm

lemma M1_hasDerivAt_G {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (d μ : ℝ) :
    HasDerivAt (fun μ => 2 * cdf ϕ (μ * d) - 1) (2 * (d * ϕ (μ * d))) μ := by
  have h := (M1_cdf_hasDerivAt hϕ (μ * d)).comp μ ((hasDerivAt_id μ).mul_const d)
  have h2 := (h.const_mul 2).sub_const 1
  have e : (2 * (d * ϕ (μ * d))) = 2 * (ϕ (μ * d) * (1 * d)) := by ring
  rw [e]; exact h2

lemma M1_G_concave {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {d : ℝ} (hd : 0 ≤ d) :
    ConcaveOn ℝ (Ici 0) (fun μ => 2 * cdf ϕ (μ * d) - 1) := by
  have hD : ∀ μ, deriv (fun μ => 2 * cdf ϕ (μ * d) - 1) μ = 2 * (d * ϕ (μ * d)) :=
    fun μ => (M1_hasDerivAt_G hϕ d μ).deriv
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
  · exact (continuous_iff_continuousAt.2 fun μ =>
      (M1_hasDerivAt_G hϕ d μ).continuousAt).continuousOn
  · exact fun μ _ => (M1_hasDerivAt_G hϕ d μ).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ici] at hx hy
    rw [hD, hD]
    have hx' : (0:ℝ) ≤ x * d := mul_nonneg (le_of_lt hx) hd
    have hy' : (0:ℝ) ≤ y * d := mul_nonneg (le_of_lt hy) hd
    have := hϕ.2.2.2.2.2 hx' hy' (mul_le_mul_of_nonneg_right hxy hd)
    have := mul_le_mul_of_nonneg_left this hd
    linarith

end IncentInfoAcq

open IncentInfoAcq in
theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (d : ℝ) (hd : 0 ≤ d) :
    ConcaveOn ℝ (Set.Ici 0) (fun lam => E ϕ lam (cutoff d)) ∧
      ∀ c : ℝ → ℝ, CostClassC c → ConcaveOn ℝ (Set.Ici 0) (fun lam => E ϕ lam (cutoff d) - c lam) := by
  have hcon : ConcaveOn ℝ (Set.Ici 0) (fun lam => E ϕ lam (cutoff d)) :=
    (M1_G_concave hϕ hd).congr (fun μ hμ => (cutoff_truthful ϕ hϕ d μ hd hμ).2.symm)
  refine ⟨hcon, fun c hc => ?_⟩
  exact hcon.sub hc.2.2.2
