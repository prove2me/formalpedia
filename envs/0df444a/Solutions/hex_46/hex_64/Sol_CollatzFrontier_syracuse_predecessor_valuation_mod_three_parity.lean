-- Prove2me | solution 1 for CollatzFrontier.syracuse_predecessor_valuation_mod_three_parity
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-03T00:50:55.768778+00:00
-- url     : https://prove2.me/submissions/d08c1fea-ac56-42ed-8d5d-2aa5f37929a2

import Mathlib
open Nat
lemma even_succ_not (v : ℕ) (he : Even v) : ¬ Even (v+1) := by
  rcases he with ⟨k, hk⟩
  subst v
  intro h
  rcases h with ⟨l, hl⟩
  omega
lemma odd_succ_even (v : ℕ) (he : ¬ Even v) : Even (v+1) := by
  have ho : Odd v := Nat.not_even_iff_odd.mp he
  rcases ho with ⟨k, hk⟩
  subst v
  exact ⟨k+1, by omega⟩
lemma pow2_mod3 (v : ℕ) : 2 ^ v % 3 = if Even v then 1 else 2 := by
  induction v with
  | zero => simp
  | succ v ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases he : Even v
      · have hn := even_succ_not v he
        simp [he, hn]
      · have hn := odd_succ_even v he
        simp [he, hn]
theorem solution (n m v : ℕ) (h : 2 ^ v * m = 3 * n + 1) :
    m % 3 ≠ 0 ∧ (Even v ↔ m % 3 = 1) := by
  have hmod : (2 ^ v * m) % 3 = 1 := by rw [h]; omega
  rw [Nat.mul_mod, pow2_mod3] at hmod
  by_cases he : Even v
  · simp [he] at hmod
    exact ⟨by omega, ⟨fun _ => hmod, fun _ => he⟩⟩
  · simp [he] at hmod
    have hm2 : m % 3 = 2 := by
      clear h he
      omega
    refine ⟨by rw [hm2]; norm_num, ?_⟩
    constructor
    · intro hhEven
      exact False.elim (he hhEven)
    · intro hhmod
      rw [hm2] at hhmod
      norm_num at hhmod
