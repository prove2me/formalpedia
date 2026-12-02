-- Prove2me | solution 1 for Besicovitch.IsConnected.isCountablyOneRectifiable_of_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:19:33.884685+00:00
-- url     : https://prove2.me/submissions/88f79436-2b82-49dd-8b6f-f9a9ba7624a1

module
public import Definitions.hex_2c.hex_c5.Def_Besicovitch_Rectifiability_Continuum
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
public import Definitions.hex_c0.hex_ee.Def_Besicovitch_Geometry_CompactConvexHull
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Definitions.hex_2a.hex_4f.Def_Besicovitch_Rectifiability_FiniteContinuum
public import Theorems.hex_81.hex_a6.Thm_Besicovitch_IsConnected_exists_lipschitzWith_range_eq
public import Theorems.hex_d1.hex_76.Thm_Besicovitch_isCountablyOneRectifiable_empty
attribute [local simp] Besicovitch.isCountablyOneRectifiable_empty


section
@[expose] public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal unitInterval
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
@[simp]
private theorem polygonalChain_nil (x : E) :
    polygonalChain x [] = fun _ ↦ x := rfl
@[simp]
private theorem polygonalChain_zero (x : E)
    (l : List E) :
    polygonalChain x l 0 = x := by
  cases l <;> simp [polygonalChain]
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [MeasurableSpace E] [BorelSpace E]
end Besicovitch
end
end
end

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal unitInterval
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [MeasurableSpace E] [BorelSpace E]
namespace Besicovitch
namespace IsConnected
theorem _root_.solution [CompleteSpace E] {s : Set E}
    (hs : IsConnected s) (hsc : IsCompact s) (hmeasure : μH[1] s ≠ ∞) :
    IsCountablyOneRectifiable s := by
  obtain ⟨K, f, hf, hfs⟩ := IsConnected.exists_lipschitzWith_range_eq hs hsc hmeasure
  refine ⟨fun _ ↦ f, fun _ ↦ ⟨K, hf⟩, ?_⟩
  simp only [hfs]
  rw [Set.iUnion_const, sdiff_self, measure_empty]
end IsConnected
end Besicovitch
