-- Prove2me | solution 1 for FoundationsML.MultiClass.erm_oracle_inequality_expected_risk
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:40:07.17822+00:00
-- url     : https://prove2.me/submissions/e533dabd-0c62-4c1a-986e-bb44ed69aae1

import Mathlib
open MeasureTheory

theorem solution {Ω F : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Set F) (R : F → ℝ) (Remp : Ω → F → ℝ) (Δ : Ω → ℝ) (fhat : Ω → F)
    (hfhatC : ∀ ω, fhat ω ∈ C)
    (hERM : ∀ ω, ∀ g ∈ C, Remp ω (fhat ω) ≤ Remp ω g)
    (hdev : ∀ ω, ∀ f ∈ C, |Remp ω f - R f| ≤ Δ ω)
    (hRint : Integrable (fun ω => R (fhat ω)) μ) (hΔint : Integrable Δ μ) :
    ∀ g ∈ C, ∫ ω, R (fhat ω) ∂μ ≤ R g + 2 * ∫ ω, Δ ω ∂μ := by
  intro g hg
  have hpt : ∀ ω, R (fhat ω) ≤ R g + 2 * Δ ω := by
    intro ω
    have h1 := abs_le.1 (hdev ω _ (hfhatC ω))
    have h2 := abs_le.1 (hdev ω g hg)
    have h3 := hERM ω g hg
    linarith [h1.1, h2.2]
  calc ∫ ω, R (fhat ω) ∂μ ≤ ∫ ω, (R g + 2 * Δ ω) ∂μ :=
        integral_mono hRint ((integrable_const _).add (hΔint.const_mul 2)) hpt
    _ = R g + 2 * ∫ ω, Δ ω ∂μ := by
        rw [integral_add (integrable_const _) (hΔint.const_mul 2), integral_const,
          integral_const_mul]
        simp
