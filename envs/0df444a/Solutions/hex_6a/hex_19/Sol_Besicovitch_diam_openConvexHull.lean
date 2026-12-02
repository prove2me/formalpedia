-- Prove2me | solution 1 for Besicovitch.diam_openConvexHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:39.445418+00:00
-- url     : https://prove2.me/submissions/21008e0c-e296-42a6-9ea7-477568f65740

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
    Metric.diam (openConvexHull s) = Metric.diam s := by
  have hsubset : s ⊆ openConvexHull s := subset_openConvexHull hs
  by_cases hbounded : IsBounded s
  · have hconvexHull_bounded : IsBounded (convexHull ℝ s) := by simpa using hbounded
    have hopen_bounded : IsBounded (openConvexHull s) :=
      hconvexHull_bounded.subset interior_subset
    apply le_antisymm
    · calc
        Metric.diam (openConvexHull s) ≤ Metric.diam (convexHull ℝ s) :=
          Metric.diam_mono interior_subset hconvexHull_bounded
        _ = Metric.diam s := convexHull_diam s
    · exact Metric.diam_mono hsubset hopen_bounded
  · have hopen_unbounded : ¬IsBounded (openConvexHull s) := fun h ↦ hbounded (h.subset hsubset)
    rw [Metric.diam_eq_zero_of_unbounded hbounded,
      Metric.diam_eq_zero_of_unbounded hopen_unbounded]
end Besicovitch
