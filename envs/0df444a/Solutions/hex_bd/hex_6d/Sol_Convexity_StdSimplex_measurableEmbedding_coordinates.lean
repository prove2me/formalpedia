-- Prove2me | solution 1 for Convexity.StdSimplex.measurableEmbedding_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:16.663414+00:00
-- url     : https://prove2.me/submissions/92a8a547-9beb-463a-b1c2-ac1bc8d44f93

module
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Theorems.hex_05.hex_bd.Thm_Convexity_StdSimplex_isClosedEmbedding_coordinates

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Classical
open Convexity Convexity.StdSimplex
variable {R : Type*} [Semiring R] [PartialOrder R]
variable {ι : Type*} [Fintype ι]
namespace Convexity.StdSimplex
theorem _root_.solution :
    MeasurableEmbedding (coordinates (R := ℝ) (ι := ι)) :=
  isClosedEmbedding_coordinates.measurableEmbedding
end Convexity.StdSimplex
