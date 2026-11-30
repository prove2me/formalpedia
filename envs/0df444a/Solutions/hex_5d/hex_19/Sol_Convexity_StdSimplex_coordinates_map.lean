-- Prove2me | solution 1 for Convexity.StdSimplex.coordinates_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:02:54.771531+00:00
-- url     : https://prove2.me/submissions/d20ae161-a282-41b9-8eac-467704a3ef2e

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Definitions.hex_33.hex_14.Def_StdSimplexMeasure_Aggregation
public import Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
open Convexity Convexity.StdSimplex
variable {κ : Type*} [Fintype κ]
variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
namespace Convexity.StdSimplex
theorem _root_.solution (f : ι → κ) (s : StdSimplex R ι) :
    coordinates (s.map f) = stdSimplexAggregate f (coordinates s) :=
  weights_map_eq_stdSimplexAggregate f s
end Convexity.StdSimplex
