-- Prove2me | solution 1 for Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:50:59.69805+00:00
-- url     : https://prove2.me/submissions/5ab83758-3b54-427c-a3ed-718936cd5c4e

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
theorem _root_.solution (i : ι) (s : StdSimplex R ι) :
    ((equivFreeCoords i).symm s : {j : ι // j ≠ i} → R) =
      stdSimplexCoordProj i (fun j ↦ s.weights j) :=
  rfl
end Convexity.StdSimplex
