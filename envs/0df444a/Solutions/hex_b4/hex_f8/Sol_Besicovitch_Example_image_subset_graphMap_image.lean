-- Prove2me | solution 1 for Besicovitch.Example.image_subset_graphMap_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:07:32.742093+00:00
-- url     : https://prove2.me/submissions/1f661af2-ee7b-472f-ac49-577c3a3fd545

module
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Definitions.hex_ec.hex_16.Def_Besicovitch_Example_Reduction
public import Theorems.hex_90.hex_fc.Thm_Besicovitch_Example_graphMap_eq_of_mem

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {f : ℝ → Plane} {S : Set ℝ}
    (hS : S ⊆ f ⁻¹' besicovitchSet) :
    f '' S ⊆ graphMap '' ((fun t ↦ f t 0) '' S) := by
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨f t 0, ⟨t, ht, rfl⟩, graphMap_eq_of_mem (hS ht)⟩
end Besicovitch.Example
