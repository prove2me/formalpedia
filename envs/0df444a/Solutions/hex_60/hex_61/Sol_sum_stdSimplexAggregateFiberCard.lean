-- Prove2me | solution 1 for sum_stdSimplexAggregateFiberCard
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:53.935676+00:00
-- url     : https://prove2.me/submissions/4de0d3d0-a575-4879-923d-56addcf90e4a

module
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Data.Fintype.BigOperators
public import Definitions.hex_33.hex_14.Def_StdSimplexMeasure_Aggregation

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
open scoped Classical
open Convexity
theorem _root_.solution {κ : Type*} [Fintype κ] (f : ι → κ) :
    ∑ k, stdSimplexAggregateFiberCard f k = Fintype.card ι := by
  let e : (Σ k, {i : ι // f i = k}) ≃ ι :=
    { toFun := fun x => x.2.1
      invFun := fun i => ⟨f i, i, rfl⟩
      left_inv := by rintro ⟨k, i, hi⟩; subst k; rfl
      right_inv := fun _ => rfl }
  unfold stdSimplexAggregateFiberCard
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr e
