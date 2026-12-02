-- Prove2me | solution 1 for Besicovitch.measure_iUnion_diameterThickening_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:16:58.619465+00:00
-- url     : https://prove2.me/submissions/1b8f255f-0497-41c5-8715-e091bd22ff19

module
public import Definitions.hex_f6.hex_e9.Def_Besicovitch_Rectifiability_BadConvexPacking
public import Definitions.hex_94.hex_ab.Def_Besicovitch_Rectifiability_BadConvexThickening
public import Theorems.hex_cb.hex_2c.Thm_Besicovitch_ediam_diameterThickening_le
public import Theorems.hex_85.hex_e3.Thm_Besicovitch_isBounded_of_mem_badConvexSets
public import Theorems.hex_6a.hex_7a.Thm_Besicovitch_isOpen_diameterThickening


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]
namespace Besicovitch
theorem _root_.solution {mu : Measure E}
    (hmu : IsStraightMeasure mu) {alpha p : ℝ} (halpha : 0 < alpha) (hp : 0 ≤ p)
    {F : Set E} {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha) (hcountable : chosen.Countable) :
    mu (⋃ V : chosen, diameterThickening p (V : Set E)) ≤
      ENNReal.ofReal (2 * p + 1) *
        ∑' V : chosen, Metric.ediam (V : Set E) := by
  letI : Countable chosen := hcountable.to_subtype
  calc
    mu (⋃ V : chosen, diameterThickening p (V : Set E)) ≤
        ∑' V : chosen, mu (diameterThickening p (V : Set E)) :=
      measure_iUnion_le _
    _ ≤ ∑' V : chosen,
        Metric.ediam (diameterThickening p (V : Set E)) :=
      ENNReal.tsum_le_tsum fun V ↦
        hmu _ (isOpen_diameterThickening p (V : Set E)).measurableSet
    _ ≤ ∑' V : chosen,
        ENNReal.ofReal (2 * p + 1) * Metric.ediam (V : Set E) :=
      ENNReal.tsum_le_tsum fun V ↦
        ediam_diameterThickening_le hp (isBounded_of_mem_badConvexSets halpha
          (hchosen V.property))
    _ = ENNReal.ofReal (2 * p + 1) *
        ∑' V : chosen, Metric.ediam (V : Set E) :=
      ENNReal.tsum_mul_left
end Besicovitch
