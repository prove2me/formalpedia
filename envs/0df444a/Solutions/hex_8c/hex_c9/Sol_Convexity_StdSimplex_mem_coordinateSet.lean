-- Prove2me | solution 1 for Convexity.StdSimplex.mem_coordinateSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:18:14.661616+00:00
-- url     : https://prove2.me/submissions/daef1d18-5fac-473a-bf99-4203ab28f8f0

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
theorem _root_.solution {u : ι → R} :
    u ∈ coordinateSet R ι ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 := Iff.rfl
end Convexity.StdSimplex
