-- Prove2me | solution 1 for AgainstProb.lemma_B_6
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:06:18.968272+00:00
-- url     : https://prove2.me/submissions/8ec87288-9e1c-4c48-bff0-95a2c23ca318

import Mathlib

open Finset

theorem w14_AgainstProb_lemma_B_6_abs (f : ℕ → ℝ) (N : ℕ) (A : Finset ℕ) (hA : A ⊆ range N) :
    2 * ∑ k ∈ A, f k - ∑ k ∈ range N, f k ≤ ∑ k ∈ range N, |f k| := by
  rw [← sum_sdiff hA, ← sum_sdiff (f := fun k => |f k|) hA]
  have h1 : ∑ k ∈ A, f k ≤ ∑ k ∈ A, |f k| := sum_le_sum fun k _ => le_abs_self _
  have h2 : -∑ k ∈ range N \ A, f k ≤ ∑ k ∈ range N \ A, |f k| := by
    rw [← sum_neg_distrib]; exact sum_le_sum fun k _ => neg_le_abs _
  linarith

theorem w14_AgainstProb_lemma_B_6_tri (n : ℝ) (j : ℕ) :
    ∑ k ∈ range j, 2 * (n - k) / (n * (n + 1)) = j * (2 * n - j + 1) / (n * (n + 1)) := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ, ih]; push_cast; ring

theorem w14_AgainstProb_lemma_B_6_ite (g : ℕ → ℝ) (n N : ℕ) (h : n ≤ N) :
    ∑ k ∈ range N, (if k < n then g k else 0) = ∑ k ∈ range n, g k := by
  rw [← sum_filter]
  congr 1
  ext k; simp; omega

theorem solution :
    ∃ N : ℕ, ∀ m n : ℕ, 1 ≤ m → N ≤ n →
      (2 / 11 : ℝ) ≤ ∑ k ∈ Finset.range (max n m),
        |(if k < n then 2 * ((n : ℝ) - k) / ((n : ℝ) * (n + 1)) else 0) -
          (if k < m then 1 / (m : ℝ) else 0)| := by
  refine ⟨100, fun m n hm hn => ?_⟩
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : (0 : ℝ) < (n : ℝ) * (n + 1) := by positivity
  set f : ℕ → ℝ := fun k => (if k < n then 2 * ((n : ℝ) - k) / ((n : ℝ) * (n + 1)) else 0) -
          (if k < m then 1 / (m : ℝ) else 0) with hf
  have htot : ∑ k ∈ range (max n m), f k = 0 := by
    simp only [hf]
    rw [sum_sub_distrib, w14_AgainstProb_lemma_B_6_ite _ n _ (le_max_left _ _),
      w14_AgainstProb_lemma_B_6_ite (fun _ => 1 / (m : ℝ)) m _ (le_max_right _ _),
      w14_AgainstProb_lemma_B_6_tri]
    simp only [sum_const, card_range, nsmul_eq_mul]
    have : (m : ℝ) ≠ 0 := by positivity
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have key : ∀ A : Finset ℕ, A ⊆ range (max n m) → (1 / 11 : ℝ) ≤ ∑ k ∈ A, f k →
      (2 / 11 : ℝ) ≤ ∑ k ∈ range (max n m), |f k| := by
    intro A hA h
    have := w14_AgainstProb_lemma_B_6_abs f _ A hA
    rw [htot] at this
    linarith
  rcases lt_or_ge m n with hmn | hmn
  · -- m < n
    have hmnR : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
    obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, 2 * j ≤ m ∧ m ≤ 2 * j + 1 := ⟨m / 2, by omega, by omega⟩
    have hj1R : 2 * (j : ℝ) ≤ m := by exact_mod_cast hj1
    have hj2R : (m : ℝ) ≤ 2 * j + 1 := by exact_mod_cast hj2
    refine key (range j ∪ Ico m n) ?_ ?_
    · intro k hk
      simp only [mem_union, mem_range, mem_Ico] at hk
      simp only [mem_range]
      have : n ≤ max n m := le_max_left _ _
      omega
    · have hdisj : Disjoint (range j) (Ico m n) := by
        rw [disjoint_left]; intro k hk hk'
        simp only [mem_range] at hk; simp only [mem_Ico] at hk'; omega
      rw [sum_union hdisj]
      have e1 : ∑ k ∈ range j, f k
          = ∑ k ∈ range j, (2 * ((n : ℝ) - k) / ((n : ℝ) * (n + 1)) - 1 / (m : ℝ)) := by
        apply sum_congr rfl
        intro k hk
        simp only [mem_range] at hk
        simp only [hf]
        rw [if_pos (by omega), if_pos (by omega)]
      have e2 : ∑ k ∈ Ico m n, f k
          = ∑ k ∈ Ico m n, 2 * ((n : ℝ) - k) / ((n : ℝ) * (n + 1)) := by
        apply sum_congr rfl
        intro k hk
        simp only [mem_Ico] at hk
        simp only [hf]
        rw [if_pos (by omega), if_neg (by omega)]; ring
      rw [e1, e2, sum_sub_distrib, sum_Ico_eq_sub _ hmn.le, w14_AgainstProb_lemma_B_6_tri,
        w14_AgainstProb_lemma_B_6_tri, w14_AgainstProb_lemma_B_6_tri]
      simp only [sum_const, card_range, nsmul_eq_mul]
      have hjm : (j : ℝ) * (1 / (m : ℝ)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
      have hnn : (n : ℝ) * (2 * n - n + 1) / (n * (n + 1)) = 1 := by
        have : (n : ℝ) ≠ 0 := by positivity
        field_simp; ring
      rw [hnn]
      have hmain : -(9 / 22 : ℝ) ≤ (j * (2 * n - j + 1) - m * (2 * n - m + 1)) / ((n : ℝ) * (n + 1)) := by
        rw [le_div_iff₀ hD]
        nlinarith [sq_nonneg ((m : ℝ) - 2 * n / 3), mul_nonneg (sub_nonneg.2 hj2R) (sub_nonneg.2 hj1R)]
      rw [sub_div] at hmain
      linarith
  · -- n ≤ m
    have hmnR : (n : ℝ) ≤ m := by exact_mod_cast hmn
    obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, 2 * j ≤ n ∧ n ≤ 2 * j + 1 := ⟨n / 2, by omega, by omega⟩
    have hj1R : 2 * (j : ℝ) ≤ n := by exact_mod_cast hj1
    have hj2R : (n : ℝ) ≤ 2 * j + 1 := by exact_mod_cast hj2
    refine key (range j) ?_ ?_
    · intro k hk
      simp only [mem_range] at hk ⊢
      have : n ≤ max n m := le_max_left _ _
      omega
    · have e1 : ∑ k ∈ range j, f k
          = ∑ k ∈ range j, (2 * ((n : ℝ) - k) / ((n : ℝ) * (n + 1)) - 1 / (m : ℝ)) := by
        apply sum_congr rfl
        intro k hk
        simp only [mem_range] at hk
        simp only [hf]
        rw [if_pos (by omega), if_pos (by omega)]
      rw [e1, sum_sub_distrib, w14_AgainstProb_lemma_B_6_tri]
      simp only [sum_const, card_range, nsmul_eq_mul]
      have hjm : (j : ℝ) * (1 / (m : ℝ)) ≤ j * (n + 1) / ((n : ℝ) * (n + 1)) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) hD]
        have : (0 : ℝ) ≤ j := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hmnR this]
      have hmain : (1 / 11 : ℝ) ≤ (j * (2 * n - j + 1) - j * (n + 1)) / ((n : ℝ) * (n + 1)) := by
        rw [le_div_iff₀ hD]
        nlinarith
      rw [sub_div] at hmain
      linarith
