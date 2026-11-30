-- Prove2me | solution 1 for PiNat.isCompactSystem_cylinder_inter
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:42:25.052661+00:00
-- url     : https://prove2.me/submissions/732a8c9e-7224-490c-8a96-5f994ebaaaab

import Theorems.hex_2b.hex_a8.Thm_PiNat_countable_range_of_forall_mem_cylinder
import Theorems.hex_8a.hex_fd.Thm_PiNat_exists_cylinder_subset_of_mem_nhds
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

open PiNat

open Set Topology

variable {E : ℕ → Type*}


theorem solution [∀ n, TopologicalSpace (E n)]
    [∀ n, DiscreteTopology (E n)] {S : Set (∀ n, E n)} (hS : IsClosed S) :
    IsCompactSystem {s : Set (∀ n, E n) | ∃ x n, s = cylinder x n ∩ S} := by
  refine IsCompactSystem.of_nonempty_iInter fun C hC h_ne ↦ ?_
  choose x n hC using hC
  choose z hz using h_ne
  have hz_mem N i (hi : i ≤ N) : z N ∈ cylinder (x i) (n i) ∩ S := by
    rw [← hC i]
    exact mem_dissipate.mp (hz N) i hi
  -- two cylinders of the family agree on the coordinates where both are defined
  have h_compat i i' j (hj : j < n i) (hj' : j < n i') : x i j = x i' j := by
    rw [← mem_cylinder_iff.mp (hz_mem (max i i') i (le_max_left _ _)).1 j hj,
      mem_cylinder_iff.mp (hz_mem (max i i') i' (le_max_right _ _)).1 j hj']
  by_cases h_bdd : BddAbove (range n)
  · -- the longest cylinder of the family is contained in all the others
    obtain ⟨i₀, hi₀⟩ := Nat.sSup_mem (range_nonempty n) h_bdd
    have h_le i : n i ≤ n i₀ := hi₀ ▸ le_csSup h_bdd ⟨i, rfl⟩
    have h₀ := hz_mem i₀ i₀ le_rfl
    refine ⟨z i₀, mem_iInter.mpr fun i ↦ ?_⟩
    rw [hC i]
    refine ⟨mem_cylinder_iff.mpr fun j hj ↦ ?_, h₀.2⟩
    rw [mem_cylinder_iff.mp h₀.1 j (hj.trans_le (h_le i)),
      h_compat _ _ _ (hj.trans_le (h_le i)) hj]
  · -- the cylinders glue into a sequence, which belongs to `S` since `S` is closed
    classical
    let y : ∀ j, E j := fun j ↦ if h : ∃ i, j < n i then x (Nat.find h) j else z 0 j
    have hy i : y ∈ cylinder (x i) (n i) := by
      refine mem_cylinder_iff.mpr fun j hj ↦ ?_
      have h : ∃ i, j < n i := ⟨i, hj⟩
      simp only [y, h, ↓reduceDIte]
      exact h_compat _ _ _ (Nat.find_spec h) hj
    have hyS : y ∈ S := by
      refine hS.closure_subset (mem_closure_iff_nhds.mpr fun t ht ↦ ?_)
      obtain ⟨k, hk⟩ := exists_cylinder_subset_of_mem_nhds ht
      obtain ⟨_, ⟨i, rfl⟩, hki⟩ := not_bddAbove_iff.mp h_bdd k
      have hzi := hz_mem i i le_rfl
      rw [← mem_cylinder_iff_eq.mp (hy i)] at hzi
      exact ⟨z i, hk (cylinder_anti y hki.le hzi.1), hzi.2⟩
    refine ⟨y, mem_iInter.mpr fun i ↦ ?_⟩
    rw [hC i]
    exact ⟨hy i, hyS⟩
