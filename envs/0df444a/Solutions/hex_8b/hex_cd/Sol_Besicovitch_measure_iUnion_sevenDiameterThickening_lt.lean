-- Prove2me | solution 1 for Besicovitch.measure_iUnion_sevenDiameterThickening_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:52.041556+00:00
-- url     : https://prove2.me/submissions/f8aa22e2-3d35-4a8b-bf77-4fb06480b61b

module
public import Definitions.hex_f6.hex_e9.Def_Besicovitch_Rectifiability_BadConvexPacking
public import Definitions.hex_94.hex_ab.Def_Besicovitch_Rectifiability_BadConvexThickening
public import Theorems.hex_5d.hex_d3.Thm_Besicovitch_measure_iUnion_diameterThickening_le
public import Theorems.hex_2d.hex_db.Thm_Besicovitch_tsum_ediam_badConvexSets_lt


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
    (hmu : IsStraightMeasure mu) {F : Set E} (hF : MeasurableSet F)
    {alpha : ℝ} (halpha : 0 < alpha) {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha) (hcountable : chosen.Countable)
    (hdisjoint : chosen.PairwiseDisjoint id)
    (houtside : mu Fᶜ < ENNReal.ofReal (alpha / 15) * mu F) :
    mu (⋃ V : chosen, diameterThickening 7 (V : Set E)) < mu F := by
  have hsum := tsum_ediam_badConvexSets_lt hF halpha (by norm_num : (0 : ℝ) < 15)
    hchosen hcountable hdisjoint houtside
  calc
    mu (⋃ V : chosen, diameterThickening 7 (V : Set E)) ≤
        ENNReal.ofReal 15 *
          ∑' V : chosen, Metric.ediam (V : Set E) := by
      convert measure_iUnion_diameterThickening_le hmu halpha
        (by norm_num : (0 : ℝ) ≤ 7) hchosen hcountable using 1
      all_goals norm_num
    _ < ENNReal.ofReal 15 * (ENNReal.ofReal (1 / 15) * mu F) :=
      ENNReal.mul_lt_mul_right (by norm_num) ENNReal.ofReal_ne_top hsum
    _ = mu F := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 15)]
      norm_num
end Besicovitch
