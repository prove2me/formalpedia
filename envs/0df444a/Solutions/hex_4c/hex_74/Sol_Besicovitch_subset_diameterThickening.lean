-- Prove2me | solution 1 for Besicovitch.subset_diameterThickening
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:16:32.949526+00:00
-- url     : https://prove2.me/submissions/0e57ac8e-f2a1-46cd-80e1-7bb25ee8f9fe

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]
namespace Besicovitch
theorem _root_.solution {p : ℝ} {s : Set X}
    (hpositive : 0 < p * Metric.diam s) : s ⊆ diameterThickening p s := by
  exact Metric.self_subset_thickening hpositive s
end Besicovitch
