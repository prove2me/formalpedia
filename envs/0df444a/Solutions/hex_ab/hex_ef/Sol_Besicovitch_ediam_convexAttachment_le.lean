-- Prove2me | solution 1 for Besicovitch.ediam_convexAttachment_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:52.642141+00:00
-- url     : https://prove2.me/submissions/5e19e7d8-7d4b-440d-9b0e-c976e706d641

module
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Convex.TotallyBounded
public import Definitions.hex_2b.hex_7a.Def_Besicovitch_Rectifiability_ConvexAttachment
public import Theorems.hex_cb.hex_2c.Thm_Besicovitch_ediam_diameterThickening_le


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Besicovitch
theorem _root_.solution {F V : Set E} (hV : IsBounded V) :
    Metric.ediam (convexAttachment F V) ≤ ENNReal.ofReal 5 * Metric.ediam V := by
  calc
    Metric.ediam (convexAttachment F V) =
        Metric.ediam (convexHull ℝ (F ∩ diameterThickening 2 V)) :=
      Metric.ediam_closure _
    _ = Metric.ediam (F ∩ diameterThickening 2 V) := convexHull_ediam _
    _ ≤ Metric.ediam (diameterThickening 2 V) := Metric.ediam_mono inter_subset_right
    _ ≤ ENNReal.ofReal 5 * Metric.ediam V := by
      convert ediam_diameterThickening_le (by norm_num : (0 : ℝ) ≤ 2) hV using 1
      all_goals norm_num
end Besicovitch
