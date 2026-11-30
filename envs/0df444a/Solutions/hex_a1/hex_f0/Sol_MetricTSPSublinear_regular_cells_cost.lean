-- Prove2me | solution 1 for MetricTSPSublinear.regular_cells_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:46:23.415203+00:00
-- url     : https://prove2.me/submissions/3e1815e5-7ed3-448e-9091-cef1a54dc072

import Mathlib

open Finset

theorem solution {n : ℕ} {ι : Type} (cells : Finset ι) (V : ι → Finset (Fin n)) (a C : ℝ) (hC : 0 ≤ C)
    (hdisj : (cells : Set ι).PairwiseDisjoint V)
    (hsize : ∀ P ∈ cells, ((V P).card : ℝ) ≤ (n : ℝ) ^ a)
    (cost : ι → ℝ) (hcost : ∀ P ∈ cells, cost P ≤ C * ((V P).card : ℝ) ^ 2) :
    ∑ P ∈ cells, cost P ≤ C * (n : ℝ) ^ (1 + a) := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : ∀ P ∈ cells, (V P).card = 0 := fun P _ => by
      rw [Finset.card_eq_zero]; exact Finset.eq_empty_of_forall_notMem (fun x => Fin.elim0 x)
    calc ∑ P ∈ cells, cost P ≤ ∑ P ∈ cells, C * ((V P).card : ℝ) ^ 2 := sum_le_sum hcost
      _ = 0 := by apply sum_eq_zero; intro P hP; simp [this P hP]
      _ ≤ C * ((0 : ℕ) : ℝ) ^ (1 + a) := by
        apply mul_nonneg hC; exact Real.rpow_nonneg (by simp) _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have htot : ∑ P ∈ cells, ((V P).card : ℝ) ≤ n := by
    have hcard : (cells.biUnion V).card = ∑ P ∈ cells, (V P).card := card_biUnion hdisj
    have hle : (cells.biUnion V).card ≤ n := by
      calc (cells.biUnion V).card ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
        _ = n := by simp
    rw [hcard] at hle; exact_mod_cast hle
  calc ∑ P ∈ cells, cost P ≤ ∑ P ∈ cells, C * ((V P).card : ℝ) ^ 2 := sum_le_sum hcost
    _ ≤ ∑ P ∈ cells, C * ((n : ℝ) ^ a * (V P).card) := by
        apply sum_le_sum; intro P hP
        apply mul_le_mul_of_nonneg_left _ hC
        rw [sq]; exact mul_le_mul_of_nonneg_right (hsize P hP) (Nat.cast_nonneg _)
    _ = C * (n : ℝ) ^ a * ∑ P ∈ cells, ((V P).card : ℝ) := by rw [mul_sum]; simp [mul_assoc]
    _ ≤ C * (n : ℝ) ^ a * n := mul_le_mul_of_nonneg_left htot (mul_nonneg hC (Real.rpow_nonneg hn0.le _))
    _ = C * (n : ℝ) ^ (1 + a) := by
        rw [Real.rpow_add hn0, Real.rpow_one]; ring
