-- Prove2me | solution 1 for MeasureTheory.IsPavingAnalytic.analyticSet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:33:43.847295+00:00
-- url     : https://prove2.me/submissions/14eda19b-f693-476d-bbea-3a1859108385

import Theorems.hex_e8.hex_8f.Thm_MeasureTheory_AnalyticSet_prod
import Theorems.hex_93.hex_ae.Thm_MeasureTheory_isClosed_setOf_forall_dissipate_nonempty
import Theorems.hex_f5.hex_87.Thm_MeasureTheory_mem_fst_image_iInter_iUnion_prod_iff
import Theorems.hex_49.hex_d0.Thm_MeasureTheory_mem_prodSigmaDelta_iff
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


theorem solution [T2Space X] (hp : ∀ t ∈ p, AnalyticSet t)
    (hs : IsPavingAnalytic p s) :
    AnalyticSet s := by
  obtain ⟨𝓚, q, hq, t, ht, rfl⟩ := hs
  obtain ⟨A, hA, K, hK, rfl⟩ := mem_prodSigmaDelta_iff.mp ht
  -- the closed set of sequences `σ` such that the sets `K n (σ n)` have a common point
  let S := {σ : ℕ → ℕ | ∀ N, (dissipate (fun n ↦ K n (σ n)) N).Nonempty}
  -- `s` is the projection of an analytic subset of `X × (ℕ → ℕ)`
  let E := ⋂ n, ⋃ m, A n m ×ˢ ((fun σ : ℕ → ℕ ↦ σ n) ⁻¹' {m} ∩ S)
  have hE : AnalyticSet E := AnalyticSet.iInter fun n ↦ AnalyticSet.iUnion fun m ↦
    (hp _ (hA n m)).prod (((isClosed_discrete _).preimage (continuous_apply n)).inter
      (isClosed_setOf_forall_dissipate_nonempty K)).analyticSet
  suffices Prod.fst '' ⋂ n, ⋃ m, A n m ×ˢ K n m = Prod.fst '' E by
    rw [this]
    exact hE.image_of_continuous continuous_fst
  ext x
  rw [mem_fst_image_iInter_iUnion_prod_iff hq hK]
  simp only [mem_image, mem_iInter, mem_iUnion, mem_prod, mem_inter_iff, mem_preimage,
    mem_singleton_iff, Prod.exists, exists_and_right, exists_eq_right, E]
  constructor
  · rintro ⟨σ, hσS, hσA⟩
    exact ⟨σ, fun n ↦ ⟨σ n, hσA n, rfl, hσS⟩⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨-, -, -, hσS⟩ := hσ 0
    refine ⟨σ, hσS, fun n ↦ ?_⟩
    obtain ⟨m, hm, rfl, -⟩ := hσ n
    exact hm
