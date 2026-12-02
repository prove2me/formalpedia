-- Prove2me | solution 1 for Besicovitch.Example.hausdorffMeasure_graphMap_image_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:11:09.353556+00:00
-- url     : https://prove2.me/submissions/91178b67-d3b4-467e-bbe5-e3efe8b6bbf1

module
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Theorems.hex_14.hex_eb.Thm_Besicovitch_Example_hausdorffMeasure_graphMap_image_le_of_isOpen

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (A : Set ℝ) :
    μH[1] (graphMap '' A) ≤ 2 * volume A := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
  have hA : volume A ≠ ∞ := by
    intro h
    rw [h, ENNReal.mul_top (by norm_num)] at hfin
    exact absurd hfin (lt_irrefl _)
  have hε' : (ε : ℝ≥0∞) / 2 ≠ 0 :=
    (ENNReal.div_pos_iff.mpr ⟨(ENNReal.coe_pos.mpr hε).ne', by norm_num⟩).ne'
  have hlt : volume A < volume A + ε / 2 := ENNReal.lt_add_right hA hε'
  obtain ⟨U, hAU, hUopen, hU⟩ := Set.exists_isOpen_lt_of_lt A _ hlt
  calc μH[1] (graphMap '' A) ≤ μH[1] (graphMap '' U) := measure_mono (image_mono hAU)
    _ ≤ 2 * volume U := hausdorffMeasure_graphMap_image_le_of_isOpen hUopen
    _ ≤ 2 * (volume A + ε / 2) := by gcongr
    _ = 2 * volume A + ε := by
        have h2 : (2 : ℝ≥0∞) * ((ε : ℝ≥0∞) / 2) = ε :=
          ENNReal.mul_div_cancel' (by norm_num) (by norm_num)
        rw [mul_add, h2]
end Besicovitch.Example
