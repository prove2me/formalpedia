-- Prove2me | solution 1 for Besicovitch.ediam_openConvexHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:08:14.192571+00:00
-- url     : https://prove2.me/submissions/9570b322-4fe3-48a8-9ceb-cbf181b83015

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement
public import Theorems.hex_07.hex_0c.Thm_Besicovitch_subset_openConvexHull

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Besicovitch
theorem _root_.solution {s : Set E} (hs : IsOpen s) :
    Metric.ediam (openConvexHull s) = Metric.ediam s := by
  apply le_antisymm
  · exact (Metric.ediam_mono interior_subset).trans_eq (convexHull_ediam s)
  · exact Metric.ediam_mono (subset_openConvexHull hs)
end Besicovitch
