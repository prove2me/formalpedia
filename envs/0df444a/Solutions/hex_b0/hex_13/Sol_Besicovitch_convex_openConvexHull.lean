-- Prove2me | solution 1 for Besicovitch.convex_openConvexHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:08:11.441415+00:00
-- url     : https://prove2.me/submissions/6b7d05c4-d604-46db-9563-764a9b80e9d1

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Besicovitch
theorem _root_.solution (s : Set E) :
    Convex ℝ (openConvexHull s) :=
  (convex_convexHull ℝ s).interior
end Besicovitch
