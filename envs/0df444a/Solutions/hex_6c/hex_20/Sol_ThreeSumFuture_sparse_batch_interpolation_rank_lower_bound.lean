-- Prove2me | solution 1 for ThreeSumFuture.sparse_batch_interpolation_rank_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:04:46.176643+00:00
-- url     : https://prove2.me/submissions/b46c9813-495b-4040-813c-0927551ac99d

import Theorems.hex_fc.hex_31.Thm_ThreeSumFuture_adaptive_cache_batch_obstruction
import Theorems.hex_c9.hex_1d.Thm_ThreeSumFuture_interpolation_stencil_downset_rank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

set_option maxHeartbeats 1500000

theorem solution {I E K : Type} [Fintype I] [DecidableEq I] [DecidableEq E] [Field K]
    (queries predecessors : Finset (I → ℕ))
    (neighbors : predecessors → Finset queries)
    (hbelow : ∀ p : predecessors, ∀ q ∈ neighbors p, ∀ i, p.val i ≤ q.val i)
    (m t d D : ℕ)
    (hdegUpper : ∀ p : predecessors, (neighbors p).card ≤ D)
    (hdegLower : ∀ q : queries, d ≤ (Finset.univ.filter fun p : predecessors => q ∈ neighbors p).card)
    (hChoose : predecessors.card * (D.choose t * (queries.card - t).choose (m - t)) <
      queries.card.choose m) :
    ∃ batch : Finset queries, batch.card = m ∧
      ∀ (point : E → I → K) (stencil : (I → ℕ) → Finset E) (coeff : (I → ℕ) → E → K),
        (∀ q ∈ batch, ∀ a : I → ℕ, (∑ i, a i) ≤ ∑ i, q.val i →
          (∑ e ∈ stencil q.val, coeff q.val e * ∏ i, point e i ^ a i) =
            if a = q.val then 1 else 0) →
        m * d ≤ (batch.biUnion fun q => stencil q.val).card * t := by
  classical
  have hChoose' : Fintype.card predecessors *
      (D.choose t * (Fintype.card queries - t).choose (m - t)) < (Fintype.card queries).choose m := by
    simpa only [Fintype.card_coe] using hChoose
  obtain ⟨batch, hb, hBound, _⟩ :=
    ThreeSumFuture.adaptive_cache_batch_obstruction neighbors m t D hdegUpper hChoose'
  refine ⟨batch,hb,?_⟩
  intro point stencil coeff hExact
  let present := (Finset.univ : Finset predecessors).filter fun p => (neighbors p ∩ batch).Nonempty
  let seen := present.image (fun p : predecessors => p.val)
  have hseen : seen.card = present.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hincidence :
      (∑ q ∈ batch, (Finset.univ.filter fun p : predecessors => q ∈ neighbors p).card) =
        ∑ p : predecessors, (neighbors p ∩ batch).card := by
    calc
      _ = ∑ q ∈ batch, ∑ p : predecessors, if q ∈ neighbors p then (1 : ℕ) else 0 := by
        simp_rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ p : predecessors, ∑ q ∈ batch, if q ∈ neighbors p then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ = _ := by
        simp_rw [Finset.sum_boole, Nat.cast_id]
        apply Finset.sum_congr rfl
        intro p _
        have heq : (batch.filter fun q => q ∈ neighbors p) = neighbors p ∩ batch := by
          ext q
          simp [and_comm]
        rw [heq]
  have hsumFilter :
      (∑ p ∈ present, (neighbors p ∩ batch).card) =
        ∑ p : predecessors, (neighbors p ∩ batch).card := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hnot
    apply Finset.card_eq_zero.mpr
    by_contra h
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr h⟩)
  have hsize : m*d ≤ seen.card*t := by
    calc
      _ = ∑ _q ∈ batch, d := by simp [hb]
      _ ≤ ∑ q ∈ batch, (Finset.univ.filter fun p : predecessors => q ∈ neighbors p).card :=
        Finset.sum_le_sum (fun q _ => hdegLower q)
      _ = ∑ p ∈ present, (neighbors p ∩ batch).card := hincidence.trans hsumFilter.symm
      _ ≤ ∑ _p ∈ present, t := Finset.sum_le_sum (fun p _ => (hBound p).le)
      _ = _ := by simp [hseen]
  let queryWords := batch.image (fun q : queries => q.val)
  have unionWords : queryWords.biUnion stencil = batch.biUnion (fun q => stencil q.val) := by
    ext e
    constructor
    · intro he
      obtain ⟨q,hq,he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨q',hq',rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_biUnion.mpr ⟨q',hq',he⟩
    · intro he
      obtain ⟨q,hq,he⟩ := Finset.mem_biUnion.mp he
      exact Finset.mem_biUnion.mpr ⟨q.val,Finset.mem_image_of_mem _ hq,he⟩
  have hDown (p : I → ℕ) (hp : p ∈ seen) : ∃ q ∈ queryWords, ∀ i, p i ≤ q i := by
    obtain ⟨p',hp',rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q,hq⟩ := (Finset.mem_filter.mp hp').2
    obtain ⟨hn,hb⟩ := Finset.mem_inter.mp hq
    exact ⟨q.val, Finset.mem_image_of_mem _ hb, hbelow p' q hn⟩
  have hExactWords (q : I → ℕ) (hq : q ∈ queryWords) (a : I → ℕ) (hdeg : (∑ i, a i) ≤ ∑ i, q i) :
      (∑ e ∈ stencil q, coeff q e * ∏ i, point e i ^ a i) = if a = q then 1 else 0 := by
    obtain ⟨q',hq',rfl⟩ := Finset.mem_image.mp hq
    exact hExact q' hq' a hdeg
  have hintr := ThreeSumFuture.interpolation_stencil_downset_rank point queryWords seen stencil coeff hDown hExactWords
  rw [unionWords] at hintr
  exact hsize.trans (Nat.mul_le_mul_right t hintr)

