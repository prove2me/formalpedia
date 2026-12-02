-- Prove2me | solution 1 for Besicovitch.Example.ofReal_half_le_lowerOneDensity_graphMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:08:04.844411+00:00
-- url     : https://prove2.me/submissions/66d8954c-6462-4da0-adf0-3a6d8aa57bf3

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_c8.hex_9e.Def_Besicovitch_Example_LowerDensity
public import Theorems.hex_0b.hex_4b.Thm_Besicovitch_Example_eventually_ofReal_le_hausdorffMeasure_inter_ball

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (θ / 2) ≤ lowerOneDensity besicovitchSet (graphMap x) := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ofReal_le_hausdorffMeasure_inter_ball hx hθ,
    self_mem_nhdsWithin] with r hr hr0
  rw [mem_Ioi] at hr0
  have h2r : ENNReal.ofReal (2 * r) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl h2r) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (by linarith [hθ.1])]
  calc ENNReal.ofReal (θ / 2 * (2 * r)) = ENNReal.ofReal (θ * r) := by congr 1; ring
    _ ≤ _ := hr
end Besicovitch.Example
