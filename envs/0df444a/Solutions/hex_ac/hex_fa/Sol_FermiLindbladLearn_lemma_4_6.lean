-- Prove2me | solution 1 for FermiLindbladLearn.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:08:58.103848+00:00
-- url     : https://prove2.me/submissions/2125dc0e-ccb0-42bb-b1e1-8723eaaf9312

import Mathlib

set_option autoImplicit false
open scoped BigOperators Matrix

theorem solution {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (rank : V → ℤ) (hrank : ∀ v w, adj v w → rank v < rank w) (e a : V → ℝ)
    (he : ∀ v, 0 ≤ e v) (ha : ∀ v, 0 ≤ a v)
    (hrec : ∀ v, e v ≤ a v + ∑ w ∈ Finset.univ.filter (fun w => adj v w), e w) :
    let Adj : Matrix V V ℕ := fun v w => if adj v w then 1 else 0
    let paths : V → V → ℕ := fun v u => ∑ n ∈ Finset.range (Fintype.card V), (Adj ^ n) v u
    (∀ v, e v ≤ ∑ u, (paths v u : ℝ) * a u) ∧
    ∀ (L d : ℕ) (abd : ℝ), (∀ n, L < n → Adj ^ n = 0) →
      (∀ v, (Finset.univ.filter (fun w => adj v w)).card ≤ d) → (∀ v, a v ≤ abd) →
      ∀ v, e v ≤ (∑ j ∈ Finset.range (L + 1), (d : ℝ) ^ j) * abd := by
  intro Adj paths
  let f : V → ℕ := fun u => (Finset.univ.filter (fun x => rank x < rank u)).card
  have hf : ∀ v w, adj v w → f v < f w := by
    intro v w h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨v, by simp [hrank v w h], by simp⟩
    · intro x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hx; exact lt_trans hx (hrank v w h)
  have hfN : ∀ u, f u < Fintype.card V := by
    intro u
    apply Finset.card_lt_univ_of_notMem (x := u); simp
  have hpow : ∀ k v u, (Adj ^ k) v u ≠ 0 → f v + k ≤ f u := by
    intro k
    induction k with
    | zero =>
      intro v u h
      have : v = u := by
        by_contra hc; exact h (by simp [Matrix.one_apply, hc])
      subst this; simp
    | succ k ih =>
      intro v u h
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have h1 := ih v w (left_ne_zero_of_mul hw)
      have h2 : adj w u := by
        by_contra hc; exact hw (by simp [Adj, hc])
      have := hf w u h2; omega
  have hN : Adj ^ Fintype.card V = 0 := by
    ext v u
    by_contra h
    have h1 := hpow _ v u (by simpa using h)
    have h2 := hfN u
    omega
  have hrec' : ∀ u, e u ≤ a u + ∑ w, (Adj u w : ℝ) * e w := by
    intro u
    have : ∑ w, (Adj u w : ℝ) * e w = ∑ w ∈ Finset.univ.filter (fun w => adj u w), e w := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : adj u w <;> simp [Adj, h]
    rw [this]; exact hrec u
  have main : ∀ k v, e v ≤ ∑ u, (∑ n ∈ Finset.range k, (((Adj ^ n) v u : ℕ) : ℝ)) * a u
      + ∑ u, (((Adj ^ k) v u : ℕ) : ℝ) * e u := by
    intro k
    induction k with
    | zero => intro v; simp [Matrix.one_apply]
    | succ k ih =>
      intro v
      have hk : ∑ u, (((Adj ^ k) v u : ℕ) : ℝ) * ∑ w, (Adj u w : ℝ) * e w
          = ∑ w, (((Adj ^ (k+1)) v w : ℕ) : ℝ) * e w := by
        simp only [pow_succ, Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => by ring
      have hS : ∑ u, (∑ n ∈ Finset.range (k+1), (((Adj ^ n) v u : ℕ) : ℝ)) * a u
          = ∑ u, (∑ n ∈ Finset.range k, (((Adj ^ n) v u : ℕ) : ℝ)) * a u
            + ∑ u, (((Adj ^ k) v u : ℕ) : ℝ) * a u := by
        simp [Finset.sum_range_succ, add_mul, Finset.sum_add_distrib]
      have hle : ∑ u, (((Adj ^ k) v u : ℕ) : ℝ) * e u
          ≤ ∑ u, (((Adj ^ k) v u : ℕ) : ℝ) * (a u + ∑ w, (Adj u w : ℝ) * e w) :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hrec' u) (Nat.cast_nonneg _)
      have hsplit : ∑ u, (((Adj ^ k) v u : ℕ) : ℝ) * (a u + ∑ w, (Adj u w : ℝ) * e w)
          = ∑ u, (((Adj ^ k) v u : ℕ) : ℝ) * a u
            + ∑ u, (((Adj ^ k) v u : ℕ) : ℝ) * ∑ w, (Adj u w : ℝ) * e w := by
        simp only [mul_add, Finset.sum_add_distrib]
      have := ih v
      rw [hS, ← hk]; linarith
  have part1 : ∀ v, e v ≤ ∑ u, (paths v u : ℝ) * a u := by
    intro v
    have := main (Fintype.card V) v
    simpa [paths, hN] using this
  refine ⟨part1, ?_⟩
  intro L d abd hL hdeg habd v
  have habd0 : 0 ≤ abd := le_trans (ha v) (habd v)
  have hrow : ∀ n v, ∑ u, (Adj ^ n) v u ≤ d ^ n := by
    intro n
    induction n with
    | zero => intro v; simp [Matrix.one_apply]
    | succ n ih =>
      intro v
      have h1 : ∑ u, (Adj ^ (n+1)) v u = ∑ w, Adj v w * ∑ u, (Adj ^ n) w u := by
        simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
      have h2 : ∑ w, Adj v w = (Finset.univ.filter (fun w => adj v w)).card := by
        simp [Adj]
      calc ∑ u, (Adj ^ (n+1)) v u = ∑ w, Adj v w * ∑ u, (Adj ^ n) w u := h1
        _ ≤ ∑ w, Adj v w * d ^ n := Finset.sum_le_sum fun w _ => Nat.mul_le_mul_left _ (ih w)
        _ = (∑ w, Adj v w) * d ^ n := by rw [Finset.sum_mul]
        _ ≤ d * d ^ n := Nat.mul_le_mul_right _ (h2 ▸ hdeg v)
        _ = d ^ (n+1) := by ring
  have hrow' : ∀ n, ∑ u, (Adj ^ n) v u ≤ if n < L + 1 then d ^ n else 0 := by
    intro n
    split_ifs with h
    · exact hrow n v
    · rw [hL n (by omega)]; simp
  have hsum : ∑ u, paths v u ≤ ∑ j ∈ Finset.range (L + 1), d ^ j := by
    calc ∑ u, paths v u = ∑ n ∈ Finset.range (Fintype.card V), ∑ u, (Adj ^ n) v u := by
          simp only [paths]; rw [Finset.sum_comm]
      _ ≤ ∑ n ∈ Finset.range (Fintype.card V), if n < L + 1 then d ^ n else 0 :=
          Finset.sum_le_sum fun n _ => hrow' n
      _ = ∑ n ∈ (Finset.range (Fintype.card V)).filter (fun n => n < L + 1), d ^ n := by
          rw [Finset.sum_filter]
      _ ≤ ∑ j ∈ Finset.range (L + 1), d ^ j := by
          apply Finset.sum_le_sum_of_subset
          intro n hn; simp only [Finset.mem_filter] at hn; simpa using hn.2
  have hsumR : ∑ u, (paths v u : ℝ) ≤ ∑ j ∈ Finset.range (L + 1), (d : ℝ) ^ j := by
    exact_mod_cast hsum
  calc e v ≤ ∑ u, (paths v u : ℝ) * a u := part1 v
    _ ≤ ∑ u, (paths v u : ℝ) * abd :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (habd u) (Nat.cast_nonneg _)
    _ = (∑ u, (paths v u : ℝ)) * abd := by rw [Finset.sum_mul]
    _ ≤ (∑ j ∈ Finset.range (L + 1), (d : ℝ) ^ j) * abd :=
        mul_le_mul_of_nonneg_right hsumR habd0
