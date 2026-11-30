-- Prove2me | solution 1 for ChangingCache.UpperBound.lru_stack_property
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:08:12.943169+00:00
-- url     : https://prove2.me/submissions/b01a2025-43d5-4f92-98c5-3db2f59c4090

import Mathlib
import Definitions.hex_17.hex_8e.Def_ChangingCache_UpperBound_Model

open ChangingCache.UpperBound

namespace StackAux

variable {α : Type*} [DecidableEq α]

theorem take_erase_of_not_mem (L : List α) (p : α) (c : ℕ) (h : p ∉ L.take c) :
    (L.erase p).take c = L.take c := by
  induction L generalizing c with
  | nil => simp
  | cons x L ih =>
    cases c with
    | zero => simp
    | succ c =>
      have hx : x ≠ p := by
        intro hx; apply h; simp [hx]
      rw [List.erase_cons_tail (by simpa using hx)]
      simp only [List.take_succ_cons]
      rw [ih c (by intro h'; apply h; simp [h'])]

theorem erase_take_of_mem (L : List α) (p : α) (c : ℕ) (h : p ∈ L.take c) :
    (L.take c).erase p = (L.erase p).take (c - 1) := by
  induction L generalizing c with
  | nil => simp at h
  | cons x L ih =>
    cases c with
    | zero => simp at h
    | succ c =>
      simp only [List.take_succ_cons] at h ⊢
      by_cases hx : x = p
      · subst hx; simp
      · rw [List.erase_cons_tail (by simpa using hx), List.erase_cons_tail (by simpa using hx)]
        have h' : p ∈ L.take c := by
          rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm hx
          · exact h
        rw [ih c h']
        have hc : 1 ≤ c := by
          rcases Nat.eq_zero_or_pos c with h0 | h0
          · subst h0; simp at h'
          · omega
        rw [show c + 1 - 1 = (c - 1) + 1 by omega, List.take_succ_cons]

/-- The LRU invariant: the stack has no duplicates and the cache is its top `c(k)` entries. -/
def Good (C : ℕ → ℕ) (st : LRUState α) : Prop :=
  st.stack.Nodup ∧ st.cache = st.stack.take (lruOccupancy C st.misses)

theorem good_step (C : ℕ → ℕ) (st : LRUState α) (p : α) (h : Good C st) :
    Good C (lruStep C st p) := by
  obtain ⟨hnd, hc⟩ := h
  have hnd' : (p :: st.stack.erase p).Nodup :=
    List.nodup_cons.mpr ⟨List.Nodup.not_mem_erase hnd, hnd.erase p⟩
  unfold lruStep
  split_ifs with hp
  · refine ⟨hnd', ?_⟩
    simp only
    rw [hc] at hp ⊢
    have hpos : 1 ≤ lruOccupancy C st.misses := by
      rcases Nat.eq_zero_or_pos (lruOccupancy C st.misses) with h0 | h0
      · rw [h0] at hp; simp at hp
      · omega
    rw [erase_take_of_mem _ _ _ hp]
    rw [show lruOccupancy C st.misses = (lruOccupancy C st.misses - 1) + 1 by omega,
      List.take_succ_cons]
    simp
  · refine ⟨hnd', ?_⟩
    simp only
    rw [hc] at hp ⊢
    show (p :: st.stack.take (lruOccupancy C st.misses)).take (C (st.misses + 1)) =
      (p :: st.stack.erase p).take (min (C (st.misses + 1)) (lruOccupancy C st.misses + 1))
    rcases Nat.eq_zero_or_pos (C (st.misses + 1)) with h0 | h0
    · rw [h0]; simp
    · rw [show C (st.misses + 1) = (C (st.misses + 1) - 1) + 1 by omega,
        show min ((C (st.misses + 1) - 1) + 1) (lruOccupancy C st.misses + 1) =
          min (C (st.misses + 1) - 1) (lruOccupancy C st.misses) + 1 by omega,
        List.take_succ_cons, List.take_succ_cons, ← List.take_take,
        take_erase_of_not_mem _ _ _ hp, List.take_take]

theorem good_foldl (C : ℕ → ℕ) (σ : List α) (st : LRUState α) (h : Good C st) :
    Good C (σ.foldl (lruStep C) st) := by
  induction σ generalizing st with
  | nil => exact h
  | cons p σ ih => exact ih _ (good_step C st p h)

theorem mem_stack_step (C : ℕ → ℕ) (st : LRUState α) (p x : α) :
    x ∈ (lruStep C st p).stack ↔ x = p ∨ x ∈ st.stack := by
  unfold lruStep
  split_ifs <;>
  · simp only [List.mem_cons]
    by_cases hx : x = p
    · simp [hx]
    · simp [hx, List.mem_erase_of_ne hx]

theorem mem_stack_foldl (C : ℕ → ℕ) (σ : List α) (st : LRUState α) (x : α) :
    x ∈ (σ.foldl (lruStep C) st).stack ↔ x ∈ σ ∨ x ∈ st.stack := by
  induction σ generalizing st with
  | nil => simp
  | cons p σ ih =>
    rw [List.foldl_cons, ih, mem_stack_step]
    simp only [List.mem_cons]
    tauto

end StackAux

open StackAux in
theorem solution {α : Type*} [DecidableEq α] (C : ℕ → ℕ) (σ : List α) :
    (lruRun C σ).stack.Nodup ∧
      (lruRun C σ).cache = (lruRun C σ).stack.take (lruOccupancy C (lruRun C σ).misses) ∧
      ∀ x, x ∈ (lruRun C σ).stack ↔ x ∈ σ := by
  have hg : Good C (lruRun C σ) := good_foldl C σ _ ⟨List.nodup_nil, by simp⟩
  refine ⟨hg.1, hg.2, ?_⟩
  intro x
  unfold lruRun
  rw [mem_stack_foldl]
  simp
