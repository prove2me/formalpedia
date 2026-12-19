-- Prove2me | solution 1 for ChoresWMMS.e_lb_batch_packing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:38:22.004066+00:00
-- url     : https://prove2.me/submissions/84fba2c0-fe56-486d-bd37-07e63402254f

import Mathlib

open Finset

theorem solution {B : Type} [DecidableEq B] (S : Finset B) (cap : B → ℝ) (η : ℝ) :
    ∀ (m : ℕ) (L : B → ℝ) (s : Fin m → ℝ), (∀ x ∈ S, L x ≤ cap x) →
      (∀ k, 0 < s k ∧ s k ≤ η) →
      ∑ x ∈ S, L x + ∑ k, s k + S.card * η ≤ ∑ x ∈ S, cap x →
      ∃ f : Fin m → B, (∀ k, f k ∈ S) ∧
        ∀ x ∈ S, L x + ∑ k, (if f k = x then s k else 0) ≤ cap x := by
  intro m
  induction m with
  | zero =>
    intro L s hL _ _
    exact ⟨Fin.elim0, fun k => k.elim0, fun x hx => by simpa using hL x hx⟩
  | succ m ih =>
    intro L s hL hs hC
    -- some bin has residual ≥ η
    have hex : ∃ x ∈ S, L x + η ≤ cap x := by
      by_contra hne
      push Not at hne
      have h0 := (hs 0).1
      have hsum0 : s 0 ≤ ∑ k, s k :=
        Finset.single_le_sum (f := s) (fun k _ => (hs k).1.le) (mem_univ 0)
      by_cases hS : S = ∅
      · subst hS; simp at hC; linarith
      · have hlt : ∑ x ∈ S, cap x < ∑ x ∈ S, (L x + η) :=
          Finset.sum_lt_sum_of_nonempty (nonempty_iff_ne_empty.mpr hS) hne
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hlt
        linarith
    obtain ⟨x0, hx0S, hx0⟩ := hex
    set L' : B → ℝ := fun x => L x + if x = x0 then s 0 else 0 with hL'
    have hL'cap : ∀ x ∈ S, L' x ≤ cap x := by
      intro x hx
      simp only [hL']
      split_ifs with h
      · subst h; linarith [(hs 0).2]
      · linarith [hL x hx]
    have hsumL' : ∑ x ∈ S, L' x = ∑ x ∈ S, L x + s 0 := by
      simp only [hL', Finset.sum_add_distrib, Finset.sum_ite_eq' S x0, if_pos hx0S]
    have hC' : ∑ x ∈ S, L' x + ∑ k : Fin m, s k.succ + S.card * η ≤ ∑ x ∈ S, cap x := by
      rw [hsumL']
      have := Fin.sum_univ_succ s
      linarith
    obtain ⟨f', hf'S, hf'⟩ := ih L' (fun k => s k.succ) hL'cap (fun k => hs k.succ) hC'
    refine ⟨Fin.cons x0 f', fun k => ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) k
      · simpa using hx0S
      · simpa using hf'S k
    · have := hf' x hx
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      simp only [hL'] at this
      by_cases h : x = x0
      · subst h; simp only [if_true] at this ⊢; linarith
      · rw [if_neg (Ne.symm h)]; rw [if_neg h] at this; linarith
