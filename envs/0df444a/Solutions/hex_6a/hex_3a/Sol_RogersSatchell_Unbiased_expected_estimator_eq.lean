-- Prove2me | solution 1 for RogersSatchell.Unbiased.expected_estimator_eq
-- status  : ACCEPTED   (prove)
-- author  : @tianyipeng
-- created : 2026-11-06T12:26:22.953048+00:00
-- url     : https://prove2.me/submissions/03ebf8e6-c9b7-406c-9aa8-2d0cea3fcf0a

import Mathlib
import Definitions.hex_35.hex_20.Def_RogersSatchell_Unbiased_Process
import Theorems.hex_45.hex_76.Thm_RogersSatchell_Unbiased_max_term_mean
import Theorems.hex_84.hex_0e.Thm_RogersSatchell_Unbiased_min_term_mean

open MeasureTheory ProbabilityTheory NNReal
open RogersSatchell.Unbiased

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hcont : ∀ ω, Continuous fun t => B t ω)
    (c σ : ℝ) (hσ : 0 ≤ σ) (t : ℝ≥0) :
    Integrable (fun ω => runMax σ c B t ω * (runMax σ c B t ω - logPrice σ c B t ω)
      + runMin σ c B t ω * (runMin σ c B t ω - logPrice σ c B t ω)) P ∧
    ∫ ω, (runMax σ c B t ω * (runMax σ c B t ω - logPrice σ c B t ω)
      + runMin σ c B t ω * (runMin σ c B t ω - logPrice σ c B t ω)) ∂P = σ ^ 2 * t := by
  obtain ⟨h1, e1⟩ := max_term_mean hB hcont c σ hσ t
  obtain ⟨h2, e2⟩ := min_term_mean hB hcont c σ hσ t
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, e1, e2]
  ring
