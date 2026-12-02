-- Prove2me | solution 1 for Besicovitch.diam_convexAttachment_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:59.597045+00:00
-- url     : https://prove2.me/submissions/a2274176-d2b1-42a4-ad03-e34446872d63

module
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Convex.TotallyBounded
public import Definitions.hex_2b.hex_7a.Def_Besicovitch_Rectifiability_ConvexAttachment
public import Theorems.hex_6e.hex_6d.Thm_Besicovitch_diam_diameterThickening_le


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Besicovitch
theorem _root_.solution {F V : Set E} (hV : IsBounded V) :
    Metric.diam (convexAttachment F V) ≤ 5 * Metric.diam V := by
  calc
    Metric.diam (convexAttachment F V) =
        Metric.diam (convexHull ℝ (F ∩ diameterThickening 2 V)) :=
      Metric.diam_closure _
    _ = Metric.diam (F ∩ diameterThickening 2 V) := convexHull_diam _
    _ ≤ Metric.diam (diameterThickening 2 V) :=
      Metric.diam_mono inter_subset_right hV.thickening
    _ ≤ 5 * Metric.diam V := by
      convert diam_diameterThickening_le (by norm_num : (0 : ℝ) ≤ 2) V using 1
      all_goals norm_num
end Besicovitch
