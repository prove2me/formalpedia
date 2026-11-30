-- Prove2me | solution 1 for range_stdSimplexCoordMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:21:43.430613+00:00
-- url     : https://prove2.me/submissions/abce9bac-d981-4998-8c66-9fecdd72c374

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
variable [CommRing R]
theorem _root_.solution (i : ι) :
    Set.range (stdSimplexCoordMap (R := R) i) = stdSimplexAffineSet := by
  ext u
  constructor
  · rintro ⟨x, rfl⟩
    exact mem_fintypeAffineCoords_iff_sum.mpr (sum_stdSimplexCoordMap i x)
  · intro hu
    refine ⟨stdSimplexCoordProj i u, ?_⟩
    exact stdSimplexCoordMap_coordProj i hu
