-- Prove2me | solution 1 for Besicovitch.tsum_ediam_touchingBadConvexSets_lt_ediam
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:18:09.248432+00:00
-- url     : https://prove2.me/submissions/2d3af4a0-0126-43ad-a534-eb100ba2b298

module
public import Definitions.hex_94.hex_ab.Def_Besicovitch_Rectifiability_BadConvexThickening
public import Definitions.hex_6f.hex_f7.Def_Besicovitch_Rectifiability_BadConvexLocalization
public import Theorems.hex_aa.hex_1e.Thm_Besicovitch_mul_tsum_ediam_touchingBadConvexSets_le
public import Theorems.hex_cb.hex_2c.Thm_Besicovitch_ediam_diameterThickening_le
public import Theorems.hex_85.hex_e3.Thm_Besicovitch_isBounded_of_mem_badConvexSets


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]
namespace Besicovitch
theorem _root_.solution
    {mu : MeasureTheory.Measure E}
    {F : Set E} (hF : MeasurableSet F)
    {alpha sigma : ℝ} (halpha : 0 < alpha) (hsigma : 0 < sigma)
    {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha)
    (hcountable : chosen.Countable) (hdisjoint : chosen.PairwiseDisjoint id)
    {C : Set E} {z : E} {rho : ℝ}
    (hrho : 0 < rho)
    (hz : ∀ V : chosen, z ∉ diameterThickening 7 (V : Set E))
    (hC : C ⊆ Metric.closedBall z rho)
    (houtside : mu (Metric.ball z (2 * rho) \ F) <
      ENNReal.ofReal alpha * ENNReal.ofReal (sigma * rho / 14))
    (hCdiam : ENNReal.ofReal (sigma * rho / 2) ≤ Metric.ediam C) :
    ∑' V : touchingBadConvexSets 3 chosen C,
        Metric.ediam (diameterThickening 3 (V : Set E)) <
          Metric.ediam C := by
  have hpacking := mul_tsum_ediam_touchingBadConvexSets_le hF halpha hchosen hcountable
    hdisjoint hz hC
  have hsum : (∑' V : touchingBadConvexSets 3 chosen C,
      Metric.ediam (V : Set E)) < ENNReal.ofReal (sigma * rho / 14) := by
    exact lt_of_mul_lt_mul_left (hpacking.trans_lt houtside) (by positivity)
  calc
    (∑' V : touchingBadConvexSets 3 chosen C,
        Metric.ediam (diameterThickening 3 (V : Set E))) ≤
        ∑' V : touchingBadConvexSets 3 chosen C,
          ENNReal.ofReal 7 * Metric.ediam (V : Set E) :=
      ENNReal.tsum_le_tsum fun V ↦ by
        convert ediam_diameterThickening_le (by norm_num : (0 : ℝ) ≤ 3)
          (isBounded_of_mem_badConvexSets halpha (hchosen V.property.1)) using 1
        all_goals norm_num
    _ = ENNReal.ofReal 7 *
        ∑' V : touchingBadConvexSets 3 chosen C,
          Metric.ediam (V : Set E) :=
      ENNReal.tsum_mul_left
    _ < ENNReal.ofReal 7 * ENNReal.ofReal (sigma * rho / 14) :=
      ENNReal.mul_lt_mul_right (by norm_num) ENNReal.ofReal_ne_top hsum
    _ = ENNReal.ofReal (sigma * rho / 2) := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 7)]
      congr 1
      field_simp
      ring
    _ ≤ Metric.ediam C := hCdiam
end Besicovitch
