-- Prove2me | solution 1 for MeasureTheory.AnalyticSet.isPavingAnalytic_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:15:13.614215+00:00
-- url     : https://prove2.me/submissions/294d9b8a-1496-466a-923e-eb95f1ba07cf

import Theorems.hex_e6.hex_d4.Thm_CountableSupClosed_iSup_mem_of_countable_range
import Theorems.hex_63.hex_87.Thm_MeasureTheory_IsPavingAnalyticFor_isPavingAnalytic
import Theorems.hex_3d.hex_4a.Thm_MeasureTheory_analyticSet_iff
import Theorems.hex_64.hex_13.Thm_MeasureTheory_countableInfClosed_prodSigmaDelta
import Theorems.hex_d8.hex_70.Thm_MeasureTheory_isPavingAnalytic_empty
import Theorems.hex_2b.hex_a8.Thm_PiNat_countable_range_of_forall_mem_cylinder
import Theorems.hex_8a.hex_fd.Thm_PiNat_exists_cylinder_subset_of_mem_nhds
import Theorems.hex_02.hex_cc.Thm_PiNat_isCompactSystem_cylinders
import Definitions.hex_79.hex_0c.Def_BrownianMotion_Choquet_AnalyticSet_F000
import Mathlib.MeasureTheory.Constructions.Polish.Basic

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

section CompactSystem

variable {𝓧 𝓚 : Type*} {q : Set (Set 𝓚)}

end CompactSystem

variable {X : Type*} [TopologicalSpace X] {p : Set (Set X)} {s : Set X}


theorem solution [T2Space X] (hs : AnalyticSet s) :
    IsPavingAnalytic {t | IsClosed t} s := by
  rw [analyticSet_iff] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact isPavingAnalytic_empty ⟨∅, isClosed_empty⟩
  -- the graph of `f` is the intersection over `n` of the unions of the products
  -- `closure (f '' C) ×ˢ C`, where `C` ranges over the cylinders of length `n`
  have h_graph : {q : X × (ℕ → ℕ) | f q.2 = q.1} =
      ⋂ n, ⋃ y : ℕ → ℕ, closure (f '' PiNat.cylinder y n) ×ˢ PiNat.cylinder y n := by
    ext ⟨x, z⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_prod]
    refine ⟨fun h n ↦ ⟨z, subset_closure ⟨z, PiNat.self_mem_cylinder z n, h⟩,
      PiNat.self_mem_cylinder z n⟩, fun h ↦ ?_⟩
    -- `x` is a cluster point of `f` at `z`, hence `x = f z`
    have hx n : x ∈ closure (f '' PiNat.cylinder z n) := by
      obtain ⟨y, hxy, hzy⟩ := h n
      rwa [PiNat.mem_cylinder_iff_eq.mp hzy]
    have h_cluster : ClusterPt x (map f (𝓝 z)) := by
      rw [clusterPt_iff_forall_mem_closure]
      intro S hS
      obtain ⟨n, hn⟩ := PiNat.exists_cylinder_subset_of_mem_nhds (mem_map.mp hS)
      exact closure_mono (image_subset_iff.mpr hn) (hx n)
    exact (eq_of_nhds_neBot (h_cluster.mono hf.continuousAt)).symm
  refine IsPavingAnalyticFor.isPavingAnalytic
    ⟨_, PiNat.isCompactSystem_cylinders, {q : X × (ℕ → ℕ) | f q.2 = q.1}, ?_, by ext; simp⟩
  rw [h_graph]
  refine countableInfClosed_prodSigmaDelta.iInf_mem fun n ↦ subset_countableInfClosure ?_
  refine countableSupClosed_countableSupClosure.iSup_mem_of_countable_range
    (PiNat.countable_range_of_forall_mem_cylinder (N := n) fun y y' hy' ↦ ?_)
    fun y ↦ subset_countableSupClosure ⟨_, isClosed_closure, _, ⟨y, n, rfl⟩, rfl⟩
  rw [PiNat.mem_cylinder_iff_eq.mp hy']
