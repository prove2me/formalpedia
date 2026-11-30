-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.compactFiniteMeasureMassBoundedClusterV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:24:42.547643+00:00
-- url     : https://prove2.me/submissions/10c5abf0-61af-4a82-8c73-979da2da5705

import Mathlib.MeasureTheory.Measure.Prokhorov
open MeasureTheory Set Filter Topology
open scoped NNReal
set_option autoImplicit false
theorem solution {A : Type} [TopologicalSpace A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] [CompactSpace A]
    (mu : Nat → FiniteMeasure A) (C : NNReal)
    (hm : ∀ n, (mu n).mass ≤ C) :
    ∃ nu : FiniteMeasure A, nu.mass ≤ C ∧ MapClusterPt nu atTop mu := by
  let K : Set (FiniteMeasure A) := {m | m.mass ≤ C ∧ m (univ : Set A)ᶜ = 0}
  have hc : IsCompact K :=
    isCompact_setOfPred_finiteMeasure_le_of_isCompact C isCompact_univ
  have hmem : ∀ᶠ n in (atTop : Filter Nat), mu n ∈ K := by
    exact Eventually.of_forall fun n => ⟨hm n, by simp⟩
  obtain ⟨nu,hnu,hcl⟩ := hc.exists_mapClusterPt_of_frequently hmem.frequently
  exact ⟨nu,hnu.1,hcl⟩
