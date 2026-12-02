-- Prove2me | solution 1 for Besicovitch.isOpen_diameterThickening
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:09:16.021653+00:00
-- url     : https://prove2.me/submissions/5db3760f-f7dc-443b-b425-2b5884289e76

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
theorem _root_.solution (p : ℝ) (s : Set X) :
    IsOpen (diameterThickening p s) :=
  Metric.isOpen_thickening
end Besicovitch
