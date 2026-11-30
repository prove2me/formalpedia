-- Prove2me | solution 1 for AvramDividend.Classical.avram_ws01e_b_support_two_step_grid_survival_history_independence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-28T08:45:00.34812+00:00
-- url     : https://prove2.me/submissions/f66d9c1d-8bbf-4a8a-8020-d7078f9195f8

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Theorems.hex_15.hex_5c.Thm_AvramDividend_Classical_avram_ws01e_b_support_finite_grid_two_step_full_clock_event_factor
import Theorems.hex_6c.hex_6f.Thm_AvramDividend_Classical_chat04_esscher_weighted_finite_horizon_probability

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
/-- Two future tilted increment cylinders jointly regenerate after
finite-grid stopping, conditional on genuine clock survival. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (θ p : ℝ) (hθ : 0 ≤ θ) (hp : 0 < p)
    (τ : Ω → ℝ≥0) (grid : Finset ℝ≥0) (u v : ℝ≥0) (A : Set Ω)
    (hHistory : ∀ s ∈ grid, @MeasurableSet Ω (𝓕 s) (A ∩ {ω : Ω | τ ω = s}))
    (hBaseMiddle : ∀ s ∈ grid, @MeasurableSet Ω (𝓕 (s + u)) (A ∩ {ω : Ω | τ ω = s}))
    (hBaseFinal : ∀ s ∈ grid, @MeasurableSet Ω (𝓕 ((s + u) + v)) (A ∩ {ω : Ω | τ ω = s}))
    (B₁ B₂ : Set ℝ) (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hMiddle : ∀ s ∈ grid, @MeasurableSet Ω (𝓕 (s + u)) ((A ∩ {ω : Ω | τ ω = s}) ∩
        (fun ω : Ω => X.X (s + u) ω - X.X s ω) ⁻¹' B₁))
    (hFinal : ∀ s ∈ grid, @MeasurableSet Ω (𝓕 ((s + u) + v)) (((A ∩ {ω : Ω | τ ω = s}) ∩
        (fun ω : Ω => X.X (s + u) ω - X.X s ω) ⁻¹' B₁) ∩
        (fun ω : Ω => X.X ((s + u) + v) ω - X.X (s + u) ω) ⁻¹' B₂))
    (C : ℝ≥0 → Set ℝ) (hC : ∀ s ∈ grid, MeasurableSet (C s))
    (hClockTail : ∀ s ∈ grid, ∀ t ∈ C s, (s + u) + v ≤ Real.toNNReal t)
    (hJoint : Measurable (fun z : Ω × ℝ => ENNReal.ofReal
      (Real.exp (θ * X.X (Real.toNNReal z.2) z.1 - (Real.toNNReal z.2 : ℝ) * X.ψ θ)))) :
    ((P.prod (expMeasure p)).withDensity (fun z : Ω × ℝ => ENNReal.ofReal
        (Real.exp (θ * X.X (Real.toNNReal z.2) z.1 - (Real.toNNReal z.2 : ℝ) * X.ψ θ))))
      {z : Ω × ℝ |
        z.1 ∈ A ∧ τ z.1 ∈ grid ∧
        X.X (τ z.1 + u) z.1 - X.X (τ z.1) z.1 ∈ B₁ ∧
        X.X ((τ z.1 + u) + v) z.1 - X.X (τ z.1 + u) z.1 ∈ B₂ ∧
        z.2 ∈ C (τ z.1)} =
    (P.withDensity (fun ω : Ω => ENNReal.ofReal
      (Real.exp (θ * X.X u ω - (u : ℝ) * X.ψ θ)))) ((X.X u) ⁻¹' B₁) *
    (P.withDensity (fun ω : Ω => ENNReal.ofReal
      (Real.exp (θ * X.X v ω - (v : ℝ) * X.ψ θ)))) ((X.X v) ⁻¹' B₂) *
    ((P.prod (expMeasure p)).withDensity (fun z : Ω × ℝ => ENNReal.ofReal
        (Real.exp (θ * X.X (Real.toNNReal z.2) z.1 - (Real.toNNReal z.2 : ℝ) * X.ψ θ))))
      {z : Ω × ℝ | z.1 ∈ A ∧ τ z.1 ∈ grid ∧ z.2 ∈ C (τ z.1)} := by
  have hMiddleUniv : ∀ s ∈ grid, @MeasurableSet Ω (𝓕 (s + u)) ((A ∩ {ω : Ω | τ ω = s}) ∩
          (fun ω : Ω => X.X (s + u) ω - X.X s ω) ⁻¹' Set.univ) := by
    intro s hs
    simpa only [Set.preimage_univ, Set.inter_univ] using hBaseMiddle s hs
  have hFinalUniv : ∀ s ∈ grid, @MeasurableSet Ω (𝓕 ((s + u) + v))
        (((A ∩ {ω : Ω | τ ω = s}) ∩
          (fun ω : Ω => X.X (s + u) ω - X.X s ω) ⁻¹' Set.univ) ∩
          (fun ω : Ω => X.X ((s + u) + v) ω -
            X.X (s + u) ω) ⁻¹' Set.univ) := by
    intro s hs
    simpa only [Set.preimage_univ, Set.inter_univ] using hBaseFinal s hs
  have hBoth := avram_ws01e_b_support_finite_grid_two_step_full_clock_event_factor
    X θ p hθ hp τ grid u v A hHistory B₁ B₂ hB₁ hB₂
      hMiddle hFinal C hC hClockTail hJoint
  have hAll := avram_ws01e_b_support_finite_grid_two_step_full_clock_event_factor
    X θ p hθ hp τ grid u v A hHistory Set.univ Set.univ
      MeasurableSet.univ MeasurableSet.univ hMiddleUniv hFinalUniv
      C hC hClockTail hJoint
  have hFreshU : (P.withDensity (fun ω : Ω => ENNReal.ofReal
      (Real.exp (θ * X.X u ω - (u : ℝ) * X.ψ θ)))) Set.univ = 1 := by
    letI : IsProbabilityMeasure (P.withDensity (fun ω : Ω =>
      ENNReal.ofReal (Real.exp (θ * X.X u ω - (u : ℝ) * X.ψ θ)))) :=
      chat04_esscher_weighted_finite_horizon_probability X u θ hθ
    exact measure_univ
  have hFreshV : (P.withDensity (fun ω : Ω => ENNReal.ofReal
      (Real.exp (θ * X.X v ω - (v : ℝ) * X.ψ θ)))) Set.univ = 1 := by
    letI : IsProbabilityMeasure (P.withDensity (fun ω : Ω =>
      ENNReal.ofReal (Real.exp (θ * X.X v ω - (v : ℝ) * X.ψ θ)))) :=
      chat04_esscher_weighted_finite_horizon_probability X v θ hθ
    exact measure_univ
  simp only [Set.mem_univ, true_and, Set.preimage_univ,
    hFreshU, hFreshV, mul_one] at hAll
  rw [hBoth, hAll, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  ac_rfl
