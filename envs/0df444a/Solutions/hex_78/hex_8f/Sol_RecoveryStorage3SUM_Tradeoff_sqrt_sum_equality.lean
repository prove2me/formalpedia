-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.sqrt_sum_equality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:26:48.782249+00:00
-- url     : https://prove2.me/submissions/4ea6ae8d-2e8c-4bf4-831e-47977b062ad5

import Mathlib

set_option autoImplicit false

theorem solution (L : ℕ) (x : Fin L → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ i, Real.sqrt (x i) = Real.sqrt (L * ∑ i, x i) ↔ ∀ i j, x i = x j := by
  set y : Fin L → ℝ := fun i => Real.sqrt (x i) with hy
  have hy0 : ∀ i, 0 ≤ y i := fun i => Real.sqrt_nonneg _
  have hyx : ∀ i, y i ^ 2 = x i := fun i => Real.sq_sqrt (hx i)
  have hS0 : 0 ≤ ∑ i, y i := Finset.sum_nonneg (fun i _ => hy0 i)
  have hT0 : 0 ≤ (L : ℝ) * ∑ i, x i := mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => hx i))
  -- Lagrange identity
  have lag : ∑ i, ∑ j, (y i - y j) ^ 2 = 2 * ((L : ℝ) * ∑ i, x i - (∑ i, y i) ^ 2) := by
    have h1 : ∑ i, ∑ j, (y i - y j) ^ 2 =
        ∑ i, ∑ j, (y i ^ 2 + y j ^ 2 - 2 * (y i * y j)) := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)); ring
    rw [h1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq (∑ i, y i)]
    simp only [hyx]
    ring
  constructor
  · intro h
    have hsq : (∑ i, y i) ^ 2 = (L : ℝ) * ∑ i, x i := by
      rw [show (∑ i, y i) = ∑ i, Real.sqrt (x i) from rfl, h, Real.sq_sqrt hT0]
    have hz : ∑ i, ∑ j, (y i - y j) ^ 2 = 0 := by rw [lag, hsq]; ring
    intro i j
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin L)), 0 ≤ ∑ j, (y i - y j) ^ 2 :=
      fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz i (Finset.mem_univ _)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (y i - y j))).mp hi j
      (Finset.mem_univ _)
    have : y i = y j := by nlinarith [sq_nonneg (y i - y j)]
    rw [← hyx i, ← hyx j, this]
  · intro h
    have hz : ∑ i, ∑ j, (y i - y j) ^ 2 = 0 := by
      refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
      simp [hy, h i j]
    have hsq : (∑ i, y i) ^ 2 = (L : ℝ) * ∑ i, x i := by linarith [lag]
    rw [← hsq, Real.sqrt_sq hS0]
