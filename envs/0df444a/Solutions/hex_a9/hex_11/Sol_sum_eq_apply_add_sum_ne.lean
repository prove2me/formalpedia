-- Prove2me | solution 1 for sum_eq_apply_add_sum_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:21:18.399445+00:00
-- url     : https://prove2.me/submissions/55e83858-2aba-45b2-83b3-6145ed5e7a0e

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
theorem _root_.solution (u : ι → R) (i : ι) :
    ∑ j, u j = u i + ∑ j : {j : ι // j ≠ i}, u j := by
  classical
  exact Fintype.sum_eq_add_sum_subtype_ne u i
