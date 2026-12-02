-- Prove2me | solution 1 for Besicovitch.measurableSet_iUnion_range_of_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:19:09.794587+00:00
-- url     : https://prove2.me/submissions/414d9d53-a5ef-4da5-b423-67f474b22b30

module
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Order.IsLUB
public import Definitions.hex_c9.hex_cf.Def_Besicovitch_Rectifiability_Decomposition

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
namespace Besicovitch
theorem _root_.solution {f : ℕ → ℝ → X}
    (hf : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i)) :
    MeasurableSet (⋃ i, range (f i)) := by
  apply MeasurableSet.iUnion
  intro i
  obtain ⟨K, hK⟩ := hf i
  have hcompact : IsSigmaCompact (range (f i)) := by
    rw [← image_univ]
    exact isSigmaCompact_univ.image hK.continuous
  obtain ⟨sets, sets_compact, hsets⟩ := hcompact
  rw [← hsets]
  exact MeasurableSet.iUnion fun n ↦ (sets_compact n).isClosed.measurableSet
end Besicovitch
