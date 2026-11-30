-- Prove2me | solution 1 for MeasureTheory.isClosed_setOf_forall_dissipate_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:26:12.130935+00:00
-- url     : https://prove2.me/submissions/dc4f3a4d-af3a-43b7-bc32-f9a7668a32c7

import Theorems.hex_f5.hex_87.Thm_MeasureTheory_mem_fst_image_iInter_iUnion_prod_iff
import Theorems.hex_9e.hex_8b.Thm_PiNat_isClopen_of_forall_mem_cylinder
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.Order.CountableSupClosed
import Mathlib.Order.Filter.Bases.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.OmegaCompletePartialOrder
import Mathlib.Topology.Compactness.CompactSystem
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.Compact

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Analytic sets of a Polish space as analytic sets for a paving

We prove that in a Polish space, the analytic sets (`MeasureTheory.AnalyticSet`, the continuous
images of `ℕ → ℕ`) are the sets that are analytic for the paving of closed sets
(`MeasureTheory.IsPavingAnalytic`).

## Main statements

* `PiNat.isCompactSystem_cylinder_inter`: the intersections of the cylinders of `Π n, E n` with a
  closed set form a compact system.
* `MeasureTheory.AnalyticSet.isPavingAnalytic_isClosed`: in a Hausdorff space, an analytic set is
  analytic for the paving of closed sets.
* `MeasureTheory.AnalyticSet.prod`: the product of two analytic sets is analytic.
* `MeasureTheory.IsPavingAnalytic.analyticSet`: in a Hausdorff space, a set that is analytic for a
  paving of analytic sets is analytic.
* `MeasureTheory.analyticSet_iff_isPavingAnalytic_isClosed`: in a Polish space, a set is analytic
  if and only if it is analytic for the paving of closed sets.

## Implementation notes

For the first direction, we write an analytic set `s` as the range of a continuous map
`f : (ℕ → ℕ) → X`. The graph of `f` is the intersection over `n` of the unions of the products
`closure (f '' C) ×ˢ C`, where `C` ranges over the cylinders of length `n`. The cylinders form a
compact system, and `s` is the projection of the graph.

For the converse, we write `s` as the projection of `⋂ n, ⋃ m, A n m ×ˢ K n m`. A point `x` is in
`s` if and only if there is `σ : ℕ → ℕ` such that `x ∈ A n (σ n)` for all `n` and the sets
`K n (σ n)` have a common point. Since the sets `K n m` belong to a compact system, the second
condition defines a closed set `S` of sequences. Hence `s` is the projection of the set
`⋂ n, ⋃ m, A n m ×ˢ {σ ∈ S | σ n = m}`, which is analytic.
-/


open Set Filter Topology

/-! ### Cylinders in spaces of sequences -/

namespace PiNat

open Set Topology

variable {E : ℕ → Type*}

end PiNat

open MeasureTheory



variable {𝓧 𝓚 : Type*} {q : Set (Set 𝓚)}


theorem solution (K : ℕ → ℕ → Set 𝓚) :
    IsClosed {σ : ℕ → ℕ | ∀ N, (Set.dissipate (fun n ↦ K n (σ n)) N).Nonempty} := by
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun N ↦
    (PiNat.isClopen_of_forall_mem_cylinder (N := N + 1) fun σ τ hτ ↦ ?_).isClosed
  suffices Set.dissipate (fun n ↦ K n (σ n)) N = Set.dissipate (fun n ↦ K n (τ n)) N by
    simp [this]
  ext k
  simp only [Set.mem_dissipate]
  refine forall₂_congr fun n hn ↦ ?_
  rw [PiNat.mem_cylinder_iff.mp hτ n (Nat.lt_succ_of_le hn)]
