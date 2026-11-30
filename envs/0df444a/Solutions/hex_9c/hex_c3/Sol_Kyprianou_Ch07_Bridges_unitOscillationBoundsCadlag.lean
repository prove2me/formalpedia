-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.unitOscillationBoundsCadlag
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:03:19.625125+00:00
-- url     : https://prove2.me/submissions/7791b1bb-d9ab-4cdc-933a-80edd0061647

import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_66.hex_84.Def_Kyprianou_Ch07_UnitTimeOscillationObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    ∀ᵐ w ∂P, ∀ (n : Nat) (t : NNReal),
      (n : NNReal) ≤ t → t ≤ (n + 1 : NNReal) →
      |X t w - X n w| ≤ Kyprianou.Ch07.maximalUnitIncrement X n w := by
  filter_upwards [hX.2.2.2.2] with w hw
  intro n t hn ht
  let f : NNReal → Real := fun u => |X u w - X n w|
  have hr (s : NNReal) : Tendsto f (nhdsWithin s (Ici s)) (nhds (f s)) := by
    exact ((hw s).1.sub continuousWithinAt_const).abs
  have hl (s : NNReal) : ∃ l : Real, Tendsto f (nhdsWithin s (Iio s)) (nhds l) := by
    rcases (hw s).2 with hs | ⟨l, h⟩
    · subst s
      refine ⟨0, ?_⟩
      have he : Iio (0 : NNReal) = ∅ := by
        ext u
        simp
      simp [he]
    · refine ⟨|l - X n w|, ?_⟩
      exact (h.sub tendsto_const_nhds).abs
  obtain ⟨B, hB⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
    f hr hl ((n : NNReal) + 1)
  unfold Kyprianou.Ch07.maximalUnitIncrement
  apply le_csSup
  · refine ⟨B, ?_⟩
    rintro z ⟨u, hu, hv, rfl⟩
    apply hB
    exact ⟨⟨u, bot_le, hv⟩, rfl⟩
  · exact ⟨t, hn, ht, rfl⟩
