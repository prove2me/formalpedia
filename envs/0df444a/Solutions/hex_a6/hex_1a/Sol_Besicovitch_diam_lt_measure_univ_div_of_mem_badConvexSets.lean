-- Prove2me | solution 1 for Besicovitch.diam_lt_measure_univ_div_of_mem_badConvexSets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:16:40.43117+00:00
-- url     : https://prove2.me/submissions/9a0e9ef5-0d35-4e3f-84b1-97a7a3c83766

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement
public import Definitions.hex_f3.hex_d2.Def_Besicovitch_Rectifiability_Selection
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
public import Theorems.hex_f8.hex_6d.Thm_Besicovitch_mem_badConvexSets
public import Theorems.hex_85.hex_e3.Thm_Besicovitch_isBounded_of_mem_badConvexSets
attribute [local simp] Besicovitch.mem_badConvexSets

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
namespace Besicovitch
theorem _root_.solution {mu : Measure E}
    [IsFiniteMeasure mu] {F V : Set E} {alpha : ℝ} (halpha : 0 < alpha)
    (hV : V ∈ badConvexSets mu F alpha) :
    Metric.diam V < (mu Set.univ).toReal / alpha := by
  have hbounded := isBounded_of_mem_badConvexSets halpha hV
  have hed_finite : Metric.ediam V ≠ ∞ := Metric.isBounded_iff_ediam_ne_top.mp hbounded
  have hproduct_finite : ENNReal.ofReal alpha * Metric.ediam V ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hed_finite
  have hmass_finite : mu (V \ F) ≠ ∞ := measure_ne_top mu _
  have hreal : alpha * Metric.diam V < (mu (V \ F)).toReal := by
    have h := (ENNReal.toReal_lt_toReal hproduct_finite hmass_finite).2 hV.2.2.2
    simpa [ENNReal.toReal_ofReal halpha.le, Metric.diam] using h
  have hmass_le : (mu (V \ F)).toReal ≤ (mu Set.univ).toReal := by
    exact ENNReal.toReal_mono (measure_ne_top mu _) (measure_mono (subset_univ _))
  apply (lt_div_iff₀ halpha).2
  nlinarith
end Besicovitch
