-- Prove2me | solution 1 for stdSimplexAggregate_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:21:08.895582+00:00
-- url     : https://prove2.me/submissions/b541d6e5-2570-453d-ae36-d4a4ba52590e

module
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Data.Fintype.BigOperators
public import Definitions.hex_33.hex_14.Def_StdSimplexMeasure_Aggregation
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
open scoped Classical
open Convexity
theorem _root_.solution {κ S : Type*} [Finite κ] [Semiring S]
    (f : ι → κ) (k : κ) :
    stdSimplexAggregate f (fun _ => (1 : S)) k =
      (stdSimplexAggregateFiberCard f k : S) := by
  classical
  change (FunOnFinite.linearMap S S f (fun _ => 1)) k = _
  rw [FunOnFinite.linearMap_apply_apply]
  simp [stdSimplexAggregateFiberCard, ← Fintype.card_subtype]
