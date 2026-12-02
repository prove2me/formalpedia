-- Prove2me | solution 1 for Besicovitch.Example.volume_le_hausdorffMeasure_graphMap_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:29.157263+00:00
-- url     : https://prove2.me/submissions/a9e77c1a-f8b3-46f3-bd8b-0396f58307c1

module
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
public import Theorems.hex_a3.hex_0d.Thm_Besicovitch_Example_lipschitzWith_proj
public import Theorems.hex_37.hex_b4.Thm_Besicovitch_Example_proj_image_graphMap_image
attribute [local simp] Besicovitch.Example.graphMap_apply_zero
attribute [local simp] Besicovitch.Example.graphMap_apply_one

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (A : Set ℝ) :
    volume A ≤ μH[1] (graphMap '' A) := by
  calc volume A = μH[1] A := by rw [hausdorffMeasure_real]
    _ = μH[1] ((fun p : Plane ↦ p 0) '' (graphMap '' A)) := by rw [proj_image_graphMap_image]
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (graphMap '' A) :=
        lipschitzWith_proj.hausdorffMeasure_image_le zero_le_one _
    _ = μH[1] (graphMap '' A) := by simp
end Besicovitch.Example
