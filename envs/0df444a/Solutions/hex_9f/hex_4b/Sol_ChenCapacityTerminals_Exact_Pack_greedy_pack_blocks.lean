-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Pack.greedy_pack_blocks
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:25:21.55605+00:00
-- url     : https://prove2.me/submissions/fb62e868-7d93-4b04-8afb-b3edc7f0878a

import Definitions.hex_38.hex_86.Def_CCT_GreedyPack
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Pack

variable {α : Type} (sz : α → ℕ × ℕ) (nB mB : ℕ)

theorem gp_flatten : ∀ (xs cur : List α) (a b : ℕ),
    (packGo sz nB mB xs cur a b).flatten = cur.reverse ++ xs := by
  intro xs
  induction xs with
  | nil => intro cur a b; simp only [packGo]; split_ifs with h <;> simp [h]
  | cons x xs ih =>
    intro cur a b
    simp only [packGo]
    split_ifs
    · simp [ih]
    · rw [ih]; simp

theorem gp_le_foldr_max (l : List ℕ) (y : ℕ) (hy : y ∈ l) : y ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hy
  | cons z l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hy with h | h
    · subst h; exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem gp_blocks : ∀ (xs cur : List α) (a b : ℕ),
    a = (cur.map fun x => (sz x).1).sum → b = (cur.map fun x => (sz x).2).sum → a < nB → b < mB →
    ∀ bl ∈ packGo sz nB mB xs cur a b, bl ≠ [] ∧
      (bl.map fun x => (sz x).1).sum < nB + (bl.map fun x => (sz x).1).foldr max 0 ∧
      (bl.map fun x => (sz x).2).sum < mB + (bl.map fun x => (sz x).2).foldr max 0 := by
  intro xs
  induction xs with
  | nil =>
    intro cur a b ha hb hna hmb bl hbl
    simp only [packGo] at hbl
    split_ifs at hbl with h
    · simp at hbl
    · simp only [List.mem_singleton] at hbl
      subst hbl
      refine ⟨by simpa using h, ?_, ?_⟩
      · rw [List.map_reverse, List.sum_reverse]; omega
      · rw [List.map_reverse, List.sum_reverse]; omega
  | cons x xs ih =>
    intro cur a b ha hb hna hmb bl hbl
    simp only [packGo] at hbl
    split_ifs at hbl with h
    · rcases List.mem_cons.1 hbl with h1 | h1
      · subst h1
        have hx : x ∈ (x :: cur).reverse := by simp
        have m1 := gp_le_foldr_max _ _ (List.mem_map_of_mem (f := fun x => (sz x).1) hx)
        have m2 := gp_le_foldr_max _ _ (List.mem_map_of_mem (f := fun x => (sz x).2) hx)
        refine ⟨by simp, ?_, ?_⟩
        · have : (((x :: cur).reverse).map fun x => (sz x).1).sum = (sz x).1 + a := by
            rw [List.map_reverse, List.sum_reverse, ha]; simp
          omega
        · have : (((x :: cur).reverse).map fun x => (sz x).2).sum = (sz x).2 + b := by
            rw [List.map_reverse, List.sum_reverse, hb]; simp
          omega
      · exact ih [] 0 0 rfl rfl (by omega) (by omega) bl h1
    · push Not at h
      exact ih (x :: cur) _ _ (by simp [ha]; ring) (by simp [hb]; ring) h.1 h.2 bl hbl

theorem gp_len : ∀ (xs cur : List α) (a b : ℕ), 1 ≤ nB → 1 ≤ mB →
    ((packGo sz nB mB xs cur a b).length : ℝ) ≤
      1 + ((a + (xs.map fun x => (sz x).1).sum : ℕ) : ℝ) / nB +
        ((b + (xs.map fun x => (sz x).2).sum : ℕ) : ℝ) / mB := by
  have hn : ∀ (u : ℕ), (0 : ℝ) ≤ (u : ℝ) / nB := fun u => by positivity
  have hm : ∀ (u : ℕ), (0 : ℝ) ≤ (u : ℝ) / mB := fun u => by positivity
  intro xs
  induction xs with
  | nil =>
    intro cur a b _ _
    simp only [packGo]
    have := hn a; have := hm b
    split_ifs <;> simp <;> linarith
  | cons x xs ih =>
    intro cur a b h1 h2
    have hnB : (0 : ℝ) < nB := by exact_mod_cast h1
    have hmB : (0 : ℝ) < mB := by exact_mod_cast h2
    simp only [packGo]
    split_ifs with h
    · have ih' := ih [] 0 0 h1 h2
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
      simp only [zero_add] at ih'
      have key : (1 : ℝ) ≤ ((a + (sz x).1 : ℕ) : ℝ) / nB + ((b + (sz x).2 : ℕ) : ℝ) / mB := by
        rcases h with h | h
        · have : (1 : ℝ) ≤ ((a + (sz x).1 : ℕ) : ℝ) / nB := by
            rw [le_div_iff₀ hnB]; simp only [one_mul]; exact_mod_cast h
          have := hm (b + (sz x).2); linarith
        · have : (1 : ℝ) ≤ ((b + (sz x).2 : ℕ) : ℝ) / mB := by
            rw [le_div_iff₀ hmB]; simp only [one_mul]; exact_mod_cast h
          have := hn (a + (sz x).1); linarith
      push_cast at key ih' ⊢
      have e1 : ((a : ℝ) + ((sz x).1 + ((xs.map fun x => (sz x).1).sum : ℕ))) / nB =
          ((a : ℝ) + (sz x).1) / nB + (((xs.map fun x => (sz x).1).sum : ℕ) : ℝ) / nB := by
        rw [← add_div]; ring_nf
      have e2 : ((b : ℝ) + ((sz x).2 + ((xs.map fun x => (sz x).2).sum : ℕ))) / mB =
          ((b : ℝ) + (sz x).2) / mB + (((xs.map fun x => (sz x).2).sum : ℕ) : ℝ) / mB := by
        rw [← add_div]; ring_nf
      push_cast at e1 e2
      rw [e1, e2]; linarith
    · have := ih (x :: cur) (a + (sz x).1) (b + (sz x).2) h1 h2
      simp only [List.map_cons, List.sum_cons]
      push_cast at this ⊢
      have e1 : (a : ℝ) + (sz x).1 + ((xs.map fun x => (sz x).1).sum : ℕ) =
          a + ((sz x).1 + ((xs.map fun x => (sz x).1).sum : ℕ)) := by ring
      have e2 : (b : ℝ) + (sz x).2 + ((xs.map fun x => (sz x).2).sum : ℕ) =
          b + ((sz x).2 + ((xs.map fun x => (sz x).2).sum : ℕ)) := by ring
      push_cast at e1 e2
      rw [e1, e2] at this; exact this

end ChenCapacityTerminals.Exact.Pack

open ChenCapacityTerminals.Exact.Pack

theorem solution {α : Type} (sz : α → ℕ × ℕ) (nB mB : ℕ) (xs : List α)
    (hn : 1 ≤ nB) (hm : 1 ≤ mB) :
    (pack sz nB mB xs).flatten = xs ∧
    (∀ bl ∈ pack sz nB mB xs, bl ≠ [] ∧
      (bl.map fun x => (sz x).1).sum < nB + (bl.map fun x => (sz x).1).foldr max 0 ∧
      (bl.map fun x => (sz x).2).sum < mB + (bl.map fun x => (sz x).2).foldr max 0) ∧
    ((pack sz nB mB xs).length : ℝ) ≤
      1 + ((xs.map fun x => (sz x).1).sum : ℝ) / nB + ((xs.map fun x => (sz x).2).sum : ℝ) / mB := by
  refine ⟨?_, ?_, ?_⟩
  · unfold pack; rw [gp_flatten]; simp
  · exact gp_blocks sz nB mB xs [] 0 0 rfl rfl (by omega) (by omega)
  · have := gp_len sz nB mB xs [] 0 0 hn hm
    simp only [zero_add] at this
    exact this
