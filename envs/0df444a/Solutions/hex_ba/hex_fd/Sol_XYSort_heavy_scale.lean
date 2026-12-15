-- Prove2me | solution 1 for XYSort.heavy_scale
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T19:41:39.036687+00:00
-- url     : https://prove2.me/submissions/4c2898aa-ea93-476a-853b-15d909dc372c

import Theorems.hex_d4.hex_24.Thm_XYSort_matching_bound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.hex_5b.hex_2d.Def_XYRecords

namespace XYSort
open Finset

private theorem line_bound {n r : ℕ} (f : Cell n → Cell n) (c : Cell n → ℕ)
    (records : Cell n → List ℕ) (hrec : ∀ e ∈ active f, c e ∈ records e)
    (line : Fin n → Cell n) (s : ℕ)
    (hmiss : ∀ j, line j ∈ active f → c (line j) = s →
      ¬ n ≤ 4 * r^2 * (∑ k, (records (line k)).count s)) :
    4 * r^2 * (univ.filter fun j => line j ∈ active f ∧ c (line j) = s).card ≤ n := by
  let D := univ.filter fun j => line j ∈ active f ∧ c (line j) = s
  change 4 * r^2 * D.card ≤ n
  by_cases h : D.Nonempty
  · obtain ⟨j,hj⟩ := h
    obtain ⟨ha,he⟩ := (mem_filter.mp hj).2
    have hcount : D.card ≤ ∑ k, (records (line k)).count s := by
      rw [card_eq_sum_ones]
      refine le_trans ?_ (sum_le_sum_of_subset (subset_univ D))
      apply sum_le_sum
      intro k hk
      obtain ⟨hak,hek⟩ := (mem_filter.mp hk).2
      exact List.count_pos_iff.mpr (hek ▸ hrec _ hak)
    exact (Nat.mul_le_mul_left _ hcount).trans (le_of_not_ge (hmiss j ha he))
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem _root_.solution {n L : ℕ} (hn : 0 < n) (hL : 16 * Nat.clog 2 n < L)
    (A B : Fin n → ℤ) (f : Cell n → Cell n) (hf : Function.Involutive f)
    (hv : ∀ e ∈ active f, val A B e ≠ val A B (f e))
    (hsize : n^2 ≤ L^9 * (active f).card)
    (records : Cell n → List ℕ) (hrec : ∀ e ∈ active f, color A B f e ∈ records e) :
    ∃ e ∈ active f, kept records (L^10) e (color A B f e) := by
  by_contra h
  push Not at h
  have hs : sparse f (color A B f) (L^10) := by
    intro i s
    constructor
    · apply line_bound f (color A B f) records hrec (fun j => (i,j)) s
      intro j ha he ht
      apply h (i,j) ha
      rw [he]
      exact Or.inl ht
    · apply line_bound f (color A B f) records hrec (fun j => (j,i)) s
      intro j ha he ht
      apply h (j,i) ha
      rw [he]
      exact Or.inr ht
  have hl : 0 < L := by omega
  have hm := matching_bound hn (by positivity) A B f hf hv hs
  exact (lt_irrefl (L * n^2)) (calc
    L * n^2 ≤ L * (L^9 * (active f).card) := Nat.mul_le_mul_left L hsize
    _ = L^10 * (active f).card := by ring
    _ ≤ 16 * n^2 * Nat.clog 2 n := hm
    _ = 16 * Nat.clog 2 n * n^2 := by ring
    _ < L * n^2 := Nat.mul_lt_mul_of_pos_right hL (by positivity))
end XYSort
