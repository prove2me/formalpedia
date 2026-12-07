-- Prove2me | solution 1 for id_law_vague_limit_away0
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T14:21:12.040802+00:00
-- url     : https://prove2.me/submissions/d6602833-b2da-4ac8-be75-18a6cd332b90

import Theorems.hex_da.hex_d2.Thm_id_law_vague_toolkit_away0
import Theorems.hex_f7.hex_02.Thm_id_law_vague_mass_bound
import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory MeasureTheory.Measure ENNReal
open Filter Topology
open scoped NNReal ENNReal

theorem solution (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (μₙ : ℕ → Measure ℝ≥0) (hμ : ∀ n, IsProbabilityMeasure (μₙ n))
    (hroot : ∀ n, 0 < n → μ = (μₙ n).iteratedConv n) :
    ∃ ν : Measure ℝ≥0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ν {0} = 0 ∧
      ∀ f : ℝ≥0 → ℝ, Continuous f → HasCompactSupport f →
        (∃ a : ℝ≥0, 0 < a ∧ ∀ z, z < a → f z = 0) →
        Tendsto (fun n => ∫ z, f z ∂((φ n) • μₙ (φ n))) atTop (𝓝 (∫ z, f z ∂ν)) := by
  have hbound := id_law_vague_mass_bound μ μₙ hμ hroot
  exact id_law_vague_toolkit_away0 (fun n => n • μₙ n) hbound
