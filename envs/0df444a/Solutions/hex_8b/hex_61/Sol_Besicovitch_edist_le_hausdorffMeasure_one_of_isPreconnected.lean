-- Prove2me | solution 1 for Besicovitch.edist_le_hausdorffMeasure_one_of_isPreconnected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:18:05.526641+00:00
-- url     : https://prove2.me/submissions/ace0ee51-eafa-4525-953a-0a65cbec3106

module
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Order.IntermediateValue
public import Definitions.hex_2c.hex_c5.Def_Besicovitch_Rectifiability_Continuum

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped MeasureTheory
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
namespace Besicovitch
theorem _root_.solution {s : Set X} (hs : IsPreconnected s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : edist x y ≤ μH[1] s := by
  let f : X → ℝ := fun z ↦ dist x z
  have hf : LipschitzWith 1 f := LipschitzWith.dist_right x
  have hIcc : Icc 0 (dist x y) ⊆ f '' s := by
    simpa [f] using hs.intermediate_value hx hy hf.continuous.continuousOn
  calc
    edist x y = μH[1] (Icc 0 (dist x y)) := by
      rw [hausdorffMeasure_real, Real.volume_Icc]
      simp [edist_dist]
    _ ≤ μH[1] (f '' s) := measure_mono hIcc
    _ ≤ μH[1] s := by simpa using hf.hausdorffMeasure_image_le (d := 1) zero_le_one s
end Besicovitch
