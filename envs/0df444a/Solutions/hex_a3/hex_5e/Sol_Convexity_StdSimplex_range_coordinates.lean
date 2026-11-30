-- Prove2me | solution 1 for Convexity.StdSimplex.range_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:16.407424+00:00
-- url     : https://prove2.me/submissions/fc2d9659-4648-403d-acfa-c85aa82a0c86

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
theorem _root_.solution :
    Set.range (coordinates (R := R) (ι := ι)) = coordinateSet R ι := by
  ext u
  exact ⟨fun ⟨s, h⟩ => h ▸ coordinates_mem s,
    fun hu => ⟨ofCoordinates u hu, coordinates_ofCoordinates u hu⟩⟩
end Convexity.StdSimplex
