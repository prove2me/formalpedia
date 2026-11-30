-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.clockPlateauInteriorNoContactV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:20:26.263043+00:00
-- url     : https://prove2.me/submissions/441b6f6a-515f-4314-984f-c6a438a9c6b4

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.MeasureTheory.Measure.Support
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A strict interior point of a constant local-time plateau is not a
maximum contact, because the Stieltjes measure vanishes in a neighbourhood. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (a r u s : NNReal) (har : a < r) (hru : r < u)
    (hconst : L a w = s ∧ L u w = s)
    (hL : HasLocalTimeSupportAtMaximum X L w) :
    X r w ≠ runningMaximum X r w := by
  obtain ⟨f, hf, hs⟩ := hL
  let m := f.measure + ENNReal.ofReal (L 0 w : Real) • Measure.dirac (0 : NNReal)
  have hf0 : f.measure (Ioc a u) = 0 := by
    rw [f.measure_Ioc, hf, hf, hconst.1, hconst.2, sub_self]
    simp
  have hm0 : m (Ioc a u) = 0 := by
    change (f.measure + _ ) (Ioc a u) = 0
    rw [Measure.add_apply _ _ (Ioc a u), hf0, Measure.smul_apply]
    simp [Measure.dirac_apply', measurableSet_Ioc, Set.mem_Ioc, not_lt_of_ge zero_le]
  have hz : m (Ioo a u) = 0 := measure_mono_null Ioo_subset_Ioc_self hm0
  intro h
  have hmem : r ∈ m.support := by
    rw [show m.support = closure (MaximumContactTimes X w) from hs]
    exact subset_closure h
  apply (Measure.mem_support_iff.mp hmem)
  exact (Filter.eventually_smallSets.mpr ⟨Ioo a u, Ioo_mem_nhds har hru,
    fun V hV => by simp [measure_mono_null hV hz]⟩)
