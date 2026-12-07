-- Prove2me | solution 1 for id_law_root_sequence
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T10:57:59.997188+00:00
-- url     : https://prove2.me/submissions/5916f4d5-bcad-47ee-8eb1-5ada2911ca87

import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

theorem solution (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (hID : ProbabilityTheory.IsInfinitelyDivisible μ) :
    ∃ μₙ : ℕ → Measure ℝ≥0, (∀ n, IsProbabilityMeasure (μₙ n)) ∧
      ∀ n, 0 < n → μ = (μₙ n).iteratedConv n := by
  have hID' : ∀ n : ℕ, 0 < n → ∃ ν : Measure ℝ≥0,
      IsProbabilityMeasure ν ∧ μ = ν.iteratedConv n := hID
  have h : ∀ n : ℕ, ∃ ν : Measure ℝ≥0, IsProbabilityMeasure ν ∧
      (0 < n → μ = ν.iteratedConv n) := by
    intro n
    by_cases hn : 0 < n
    · obtain ⟨ν, hν, hμν⟩ := hID' n hn
      exact ⟨ν, hν, fun _ => hμν⟩
    · exact ⟨Measure.dirac 0, inferInstance, fun hlt => absurd hlt hn⟩
  choose μₙ hμ hroot using h
  exact ⟨μₙ, hμ, fun n hn => hroot n hn⟩
