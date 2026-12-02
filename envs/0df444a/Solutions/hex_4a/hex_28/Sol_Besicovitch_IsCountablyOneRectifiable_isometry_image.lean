-- Prove2me | solution 1 for Besicovitch.IsCountablyOneRectifiable.isometry_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:20:52.99745+00:00
-- url     : https://prove2.me/submissions/e5d2d2f0-1d95-4afb-9929-488c368e340d

module
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
public import Definitions.hex_39.hex_60.Def_Besicovitch_Rectifiability_Isometry
public import Theorems.hex_d1.hex_76.Thm_Besicovitch_isCountablyOneRectifiable_empty
attribute [local simp] Besicovitch.isCountablyOneRectifiable_empty



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
namespace Besicovitch
namespace IsCountablyOneRectifiable
theorem _root_.solution {s : Set X}
    (hs : IsCountablyOneRectifiable s) {f : X → Y} (hf : Isometry f) :
    IsCountablyOneRectifiable (f '' s) := by
  obtain ⟨g, hg, hnull⟩ := hs
  refine ⟨fun n ↦ f ∘ g n, ?_, ?_⟩
  · intro n
    obtain ⟨K, hK⟩ := hg n
    exact ⟨K, by simpa using hf.lipschitz.comp hK⟩
  · apply measure_mono_null ?_ ((hf.hausdorffMeasure_image
      (Or.inl (by norm_num)) (s \ ⋃ n, range (g n))).trans hnull)
    rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    intro hxg
    obtain ⟨n, t, ht⟩ := mem_iUnion.mp hxg
    exact hy (mem_iUnion.mpr ⟨n, t, congrArg f ht⟩)
end IsCountablyOneRectifiable
end Besicovitch
