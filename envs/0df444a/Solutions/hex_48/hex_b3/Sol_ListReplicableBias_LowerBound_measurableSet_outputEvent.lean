-- Prove2me | solution 1 for ListReplicableBias.LowerBound.measurableSet_outputEvent
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:21:16.531038+00:00
-- url     : https://prove2.me/submissions/5347ace0-3d7b-40a9-a70f-87e82e8b3451

import Mathlib
import Definitions.hex_a7.hex_69.Def_ListReplicableBias_LowerBound_ListReplicability

noncomputable section

open MeasureTheory
open scoped ENNReal
open ListReplicableBias.LowerBound

theorem solution {d N : ℕ} (A : SamplingAlgorithm d N)
    (S : Set (Option (Fin d → ℝ))) (hS : MeasurableSet S) :
    MeasurableSet {z : A.Ω × (Fin N → Bool) | A.out z.1 z.2 ∈ S} := by
  have : {z : A.Ω × (Fin N → Bool) | A.out z.1 z.2 ∈ S} =
      ⋃ x : Fin N → Bool, {ω | A.out ω x ∈ S} ×ˢ {x} := by
    ext ⟨ω, x⟩; simp
  rw [this]
  exact MeasurableSet.iUnion fun x => ((A.out_measurable x) hS).prod (measurableSet_singleton x)
