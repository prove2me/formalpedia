-- Prove2me | solution 2 for Convexity.StdSimplex.mem_coordinateSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:38:46.506487+00:00
-- url     : https://prove2.me/submissions/a57666e1-0a33-4be6-ba44-d4d5617d0d0b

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
theorem solution {u : ι → R} :
    u ∈ coordinateSet R ι ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 := by 
  exact Iff.rfl
