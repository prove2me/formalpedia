-- Prove2me | solution 2 for Convexity.StdSimplex.weights_equivFreeCoords_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:47.78833+00:00
-- url     : https://prove2.me/submissions/12e9f921-3b41-4057-8db9-06b07ac5966a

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
theorem solution (i : ι)
    (x : stdSimplexFreeCoords (R := R) i) (j : ι) :
    (equivFreeCoords i x).weights j = stdSimplexCoordMap i x.1 j := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold equivFreeCoords; try unfold weights; try unfold stdSimplexCoordMap; first | rfl | simp_all | ring | omega | grind | aesop)
