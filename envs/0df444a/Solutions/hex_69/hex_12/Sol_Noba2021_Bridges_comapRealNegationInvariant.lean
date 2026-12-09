-- Prove2me | solution 1 for Noba2021.Bridges.comapRealNegationInvariant
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:42:08.598283+00:00
-- url     : https://prove2.me/submissions/fa23a670-f50a-4d62-805a-e9da1c939883

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem solution {Ω : Type} (f : Ω → ℝ) :
    MeasurableSpace.comap (fun ω => -f ω) inferInstance = MeasurableSpace.comap f inferInstance := by
  have h (g : Ω → ℝ) : MeasurableSpace.comap (fun ω => -g ω) inferInstance ≤
      MeasurableSpace.comap g inferInstance := by
    change MeasurableSpace.comap ((fun z : ℝ => -z) ∘ g) inferInstance ≤ MeasurableSpace.comap g inferInstance
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_neg.comap_le)
  apply le_antisymm (h f)
  simpa only [neg_neg] using h (fun ω => -f ω)
