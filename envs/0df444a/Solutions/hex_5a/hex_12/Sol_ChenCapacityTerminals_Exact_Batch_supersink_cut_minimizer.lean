-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.supersink_cut_minimizer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:09:05.77602+00:00
-- url     : https://prove2.me/submissions/e824fd48-6ebc-42e2-8f43-e8b6800468c4

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset

theorem solution {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (q : V) (N : Finset V) (hcover : ∀ v, v ∈ N ∨ v = q) (hq : q ∉ N)
    (J : Finset V) (U : ℝ) :
    let f : Finset V → ℝ := fun X => arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0
    let aug : Finset (V ⊕ Unit) → ℝ := fun Y =>
      (arcs.disjSum J).sum fun a =>
        if Sum.elim (fun e => (Sum.inl (tl e) : V ⊕ Unit)) (fun v => (Sum.inl v : V ⊕ Unit)) a ∉ Y ∧
           Sum.elim (fun e => (Sum.inl (hd e) : V ⊕ Unit)) (fun _ => (Sum.inr () : V ⊕ Unit)) a ∈ Y
        then Sum.elim c (fun _ => U) a else 0
    -- the augmented cut with sink side Y has value f(X) + U |J \ X|, X the ordinary sink vertices
    (∀ Y : Finset (V ⊕ Unit), Sum.inr () ∈ Y → (Sum.inl q : V ⊕ Unit) ∉ Y →
      aug Y = f (N.filter fun v => (Sum.inl v : V ⊕ Unit) ∈ Y) +
        U * (J \ N.filter fun v => (Sum.inl v : V ⊕ Unit) ∈ Y).card) ∧
    -- hence the sink vertices of a minimum q-to-z cut minimize f(X) - U |J ∩ X|
    ∀ Y : Finset (V ⊕ Unit), Sum.inr () ∈ Y → (Sum.inl q : V ⊕ Unit) ∉ Y →
      (∀ Y' : Finset (V ⊕ Unit), Sum.inr () ∈ Y' → (Sum.inl q : V ⊕ Unit) ∉ Y' → aug Y ≤ aug Y') →
      ∀ X ⊆ N, f (N.filter fun v => (Sum.inl v : V ⊕ Unit) ∈ Y) -
          U * (J ∩ N.filter fun v => (Sum.inl v : V ⊕ Unit) ∈ Y).card ≤
        f X - U * (J ∩ X).card := by
  intro f aug
  have key : ∀ Y : Finset (V ⊕ Unit), Sum.inr () ∈ Y → (Sum.inl q : V ⊕ Unit) ∉ Y →
      aug Y = f (N.filter fun v => (Sum.inl v : V ⊕ Unit) ∈ Y) +
        U * (J \ N.filter fun v => (Sum.inl v : V ⊕ Unit) ∈ Y).card := by
    intro Y hz hqY
    have hmem : ∀ v : V, v ∈ N.filter (fun v => (Sum.inl v : V ⊕ Unit) ∈ Y) ↔
        (Sum.inl v : V ⊕ Unit) ∈ Y := by
      intro v
      rw [mem_filter]
      constructor
      · exact fun h => h.2
      · intro h
        rcases hcover v with hv | rfl
        · exact ⟨hv, h⟩
        · exact absurd h hqY
    simp only [aug, f, sum_disjSum, Sum.elim_inl, Sum.elim_inr]
    congr 1
    · apply sum_congr rfl
      intro e _
      exact if_congr (by rw [hmem, hmem]) rfl rfl
    · simp only [hz, and_true]
      have hfilt : (J.filter fun v => (Sum.inl v : V ⊕ Unit) ∉ Y) =
          J \ N.filter fun v => (Sum.inl v : V ⊕ Unit) ∈ Y := by
        ext v
        simp only [mem_filter, mem_sdiff, hmem]
      rw [← sum_filter, hfilt, sum_const, nsmul_eq_mul, mul_comm]
  refine ⟨key, ?_⟩
  intro Y hz hqY hmin X hX
  set XY := N.filter fun v => (Sum.inl v : V ⊕ Unit) ∈ Y
  let Y' : Finset (V ⊕ Unit) := insert (Sum.inr ()) (X.map Function.Embedding.inl)
  have hz' : Sum.inr () ∈ Y' := mem_insert_self _ _
  have hq' : (Sum.inl q : V ⊕ Unit) ∉ Y' := by
    simp only [Y', mem_insert, mem_map, Function.Embedding.inl_apply, reduceCtorEq, false_or,
      not_exists, not_and]
    intro x hx hxq
    cases hxq
    exact hq (hX hx)
  have hX' : (N.filter fun v => (Sum.inl v : V ⊕ Unit) ∈ Y') = X := by
    ext v
    simp only [Y', mem_filter, mem_insert, mem_map, Function.Embedding.inl_apply, reduceCtorEq,
      false_or, Sum.inl.injEq, exists_eq_right]
    exact ⟨fun h => h.2, fun h => ⟨hX h, h⟩⟩
  have h1 := hmin Y' hz' hq'
  rw [key Y hz hqY, key Y' hz' hq', hX'] at h1
  have hc1 : ((J \ XY).card : ℝ) = J.card - (J ∩ XY).card := by
    rw [← card_sdiff_add_card_inter J XY]; push_cast; ring
  have hc2 : ((J \ X).card : ℝ) = J.card - (J ∩ X).card := by
    rw [← card_sdiff_add_card_inter J X]; push_cast; ring
  rw [hc1, hc2] at h1
  linarith
