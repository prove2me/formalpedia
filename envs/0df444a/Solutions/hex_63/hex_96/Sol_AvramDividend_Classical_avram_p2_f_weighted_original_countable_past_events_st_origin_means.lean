-- Prove2me | solution 1 for AvramDividend.Classical.avram_p2_f_weighted_original_countable_past_events_st_origin_means
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-03T15:54:30.683895+00:00
-- url     : https://prove2.me/submissions/8a36e06b-a369-404a-bd13-992fdf30ec33

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_29.hex_0e.Thm_AvramDividend_Classical_avram_p2_f_weighted_original_countable_past_event_origin_means

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal

/-- Actual original marked countable past-event expectations at all
ordered endpoints equal a sum of event probabilities and origin means. -/
theorem solution
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (s t : ι → ℝ≥0) (hst : ∀ i, s i ≤ t i)
    (B : ι → Set ℝ) (hB : ∀ i, MeasurableSet (B i))
    (A : ι → Set Ω) (hA : ∀ i, MeasurableSet[𝓕 (s i)] (A i)) :
    (∫⁻ ω, ∑' i, (A i).indicator (fun ω => ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u,
        X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u))) (Ioc (s i) (t i) ×ˢ B i)) ω ∂P) =
    ∑' i, P (A i) * (∫⁻ ω, ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u,
        X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u))) (Ioc 0 (t i - s i) ×ˢ B i) ∂P) := by
  have hEndpoint (i : ι) : s i + (t i - s i) = t i := by
    calc
      s i + (t i - s i) = (t i - s i) + s i := add_comm _ _
      _ = t i := tsub_add_cancel_of_le (hst i)
  simpa only [hEndpoint] using
    (avram_p2_f_weighted_original_countable_past_event_origin_means
      X s (fun i => t i - s i) B hB A hA)
