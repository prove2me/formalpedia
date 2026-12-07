-- Prove2me | solution 1 for Kyprianou.Ch10.SupremumRepair.population_sup_le_iff_rational_barrier
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:20:19.304575+00:00
-- url     : https://prove2.me/submissions/90781b7f-c25b-4b6b-b6b8-2a5ae5d83e50

import Theorems.hex_68.hex_d9.Thm_Kyprianou_Ch10_SupremumRepair_later_rational_above
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup upcross extinction)

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (w : Ω) (z : Mass)
    (hR : ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t) :
    populationSup Y w ≤ z ↔ ∀ q : ℚ, Y.process (Real.toNNReal (q : ℝ)) w ≤ z := by
  constructor
  · intro h q
    exact (le_sSup (mem_range_self (Real.toNNReal (q : ℝ)))).trans h
  · intro h
    apply sSup_le
    rintro _ ⟨t,rfl⟩
    by_contra! hzt
    obtain ⟨q,_,hq⟩ := Kyprianou.Ch10.SupremumRepair.later_rational_above (hR t) hzt
    exact hq.not_ge (h q)

