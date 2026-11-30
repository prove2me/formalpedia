-- Prove2me | solution 1 for AvramDividend.Classical.chat08_named_stopped_grid_no_late_hit_of_finite_ruin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-23T23:22:44.707051+00:00
-- url     : https://prove2.me/submissions/343564f0-6dae-47fe-98eb-646f0f6441e8

import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit
import Theorems.hex_75.hex_31.Thm_AvramDividend_Classical_stopped_record_grid_no_late_hit_of_finite_ruin
import Mathlib.MeasureTheory.MeasurableSpace.Defs

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

/-! The finite-ruin record cutoff also applies to the official named passage-time weights. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P ℱ) (ω : Ω)
    (a b h : ℝ) (hh : 0 < h) (τ : ℝ≥0)
    (hτ : barrierRuinTime X a ω = (τ : ℝ≥0∞)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ¬ twoSidedExitUpTime X (b + (n : ℝ) * h) ω <
        barrierRuinTime X a ω := by
  obtain ⟨N, hN⟩ := stopped_record_grid_no_late_hit_of_finite_ruin
    X ω a b h hh τ hτ
  refine ⟨N, ?_⟩
  intro n hn
  change ¬ (⨅ (r : ℝ≥0)
    (_ : b + (n : ℝ) * h < X.X r ω), (r : ℝ≥0∞)) <
    barrierRuinTime X a ω
  exact hN n hn
