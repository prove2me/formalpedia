-- Prove2me | solution 1 for Convexity.StdSimplex.coordinateSet_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:18:18.385111+00:00
-- url     : https://prove2.me/submissions/3870e6b1-a833-4799-833b-8c7dd8acc3ed

module
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Classical
open Convexity Convexity.StdSimplex
variable {R : Type*} [Semiring R] [PartialOrder R]
variable {ι : Type*} [Fintype ι]
namespace Convexity.StdSimplex
theorem _root_.solution [Nontrivial R] [IsEmpty ι] : coordinateSet R ι = ∅ := by
  ext u
  simp [coordinateSet]
end Convexity.StdSimplex
