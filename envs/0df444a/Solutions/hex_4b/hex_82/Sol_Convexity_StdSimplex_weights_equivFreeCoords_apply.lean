-- Prove2me | solution 1 for Convexity.StdSimplex.weights_equivFreeCoords_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:50:52.947948+00:00
-- url     : https://prove2.me/submissions/24cc15f4-2152-4c5b-b398-658ff29f6346

module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
open Convexity
open Convexity Convexity.StdSimplex
variable [CommRing R] [PartialOrder R] [IsOrderedRing R]
namespace Convexity.StdSimplex
theorem _root_.solution (i : ι)
    (x : stdSimplexFreeCoords (R := R) i) (j : ι) :
    (equivFreeCoords i x).weights j = stdSimplexCoordMap i x.1 j :=
  rfl
end Convexity.StdSimplex
