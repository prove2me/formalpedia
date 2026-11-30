-- Prove2me | solution 1 for FoundationsML.ModelSelection.nfold_cv_error_equal_folds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:09:46.3849+00:00
-- url     : https://prove2.me/submissions/90740da2-ee96-4dd5-bb11-beb63ee1d076

import Mathlib

open Finset

theorem solution (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (L : Fin n → Fin k → ℝ) :
    (1 / (n : ℝ)) * ∑ i, ((1 / (k : ℝ)) * ∑ j, L i j) =
        (1 / ((n : ℝ) * k)) * ∑ i, ∑ j, L i j ∧
      ((∀ i j, L i j ∈ Set.Icc (0 : ℝ) 1) →
        (1 / (n : ℝ)) * ∑ i, ((1 / (k : ℝ)) * ∑ j, L i j) ∈ Set.Icc (0 : ℝ) 1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (1 / (n : ℝ)) * ∑ i, ((1 / (k : ℝ)) * ∑ j, L i j) =
      (1 / ((n : ℝ) * k)) * ∑ i, ∑ j, L i j := by
    rw [← mul_sum, ← mul_assoc]; congr 1; field_simp
  refine ⟨e, fun hL => ?_⟩
  rw [e]
  have h0 : 0 ≤ ∑ i, ∑ j, L i j := sum_nonneg fun i _ => sum_nonneg fun j _ => (hL i j).1
  have h1 : ∑ i, ∑ j, L i j ≤ (n : ℝ) * k := by
    calc ∑ i, ∑ j, L i j ≤ ∑ _i : Fin n, ∑ _j : Fin k, (1 : ℝ) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => (hL i j).2
      _ = (n : ℝ) * k := by simp
  constructor
  · positivity
  · rw [one_div_mul_eq_div, div_le_one (by positivity)]; exact h1
