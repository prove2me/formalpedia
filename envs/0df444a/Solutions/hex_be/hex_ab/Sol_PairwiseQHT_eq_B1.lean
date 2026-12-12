-- Prove2me | solution 1 for PairwiseQHT.eq_B1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:28:35.583601+00:00
-- url     : https://prove2.me/submissions/8097a898-dffd-4025-918c-869fe6195fd8

import Mathlib
open MeasureTheory Set

lemma Qnn {J : Type*} [Fintype J] (w a : J → ℝ) (ha : ∀ j, 0 < a j) :
    0 ≤ ∑ j, ∑ k, w j * w k / (a j + a k) := by
  have hint : ∀ j k, ∫ t in Ioi (0:ℝ), Real.exp (-(a j + a k) * t) = 1 / (a j + a k) := by
    intro j k
    have : -(a j + a k) < 0 := by have := ha j; have := ha k; linarith
    rw [integral_exp_mul_Ioi this]
    have h2 : a j + a k ≠ 0 := by have := ha j; have := ha k; linarith
    have h3 : -(a j + a k) ≠ 0 := neg_ne_zero.mpr h2
    simp only [mul_zero, Real.exp_zero]
    field_simp
  have hi : ∀ j k, IntegrableOn (fun t : ℝ => Real.exp (-(a j + a k) * t)) (Ioi 0) := by
    intro j k
    exact integrableOn_exp_mul_Ioi (by have := ha j; have := ha k; linarith) 0
  have e : ∑ j, ∑ k, w j * w k / (a j + a k)
      = ∫ t in Ioi (0:ℝ), (∑ j, w j * Real.exp (-(a j) * t)) ^ 2 := by
    have : ∀ t : ℝ, (∑ j, w j * Real.exp (-(a j) * t)) ^ 2
        = ∑ j, ∑ k, w j * w k * Real.exp (-(a j + a k) * t) := by
      intro t; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [show -(a j + a k) * t = -(a j) * t + -(a k) * t by ring, Real.exp_add]; ring
    simp_rw [this]
    rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun k _ => (hi j k).const_mul _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ (fun k _ => (hi j k).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, hint]; ring
  rw [e]
  exact setIntegral_nonneg measurableSet_Ioi (fun t _ => sq_nonneg _)


theorem solution {J : Type*} [Fintype J] (y c : J → ℝ) (hy : ∀ j, 0 < y j) (hc : ∀ j, 0 ≤ c j)
    (hc1 : ∑ j, c j = 1) (x : ℝ) (hx : 0 ≤ x) :
    ∑ j, (x - y j) ^ 2 / (x + y j) * c j ≤
      x ^ 2 * ∑ j, ∑ k, 2 * c j * c k / (y j + y k) - 2 * x + ∑ j, y j * c j := by
  have hxy : ∀ j, 0 < x + y j := fun j => by have := hy j; linarith
  set h : J → ℝ := fun j => y j / (x + y j) with hh
  have e1 : ∑ j, (x - y j) ^ 2 / (x + y j) * c j
      = x * ∑ j, c j + ∑ j, y j * c j - 4 * x * ∑ j, c j * h j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hxy j).ne'
    simp only [hh]; field_simp; ring
  have s1 : ∑ j, c j * h j = ∑ j, ∑ k, c j * c k * ((h j + h k) / 2) := by
    have a1 : ∑ j, c j * h j = ∑ j, ∑ k, c j * c k * h j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hc1]; ring
    have a2 : ∑ j, c j * h j = ∑ j, ∑ k, c j * c k * h k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, hc1]; ring
    have : ∑ j, ∑ k, c j * c k * ((h j + h k) / 2)
        = (∑ j, ∑ k, c j * c k * h j + ∑ j, ∑ k, c j * c k * h k) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [this, ← a1, ← a2]; ring
  have s3 : ∑ j, ∑ k, c j * c k * (3 * x) = 3 * x := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hc1]; ring
  set u : J → ℝ := fun j => c j * ((x - y j) / (x + y j)) with hu
  have hQ := Qnn u y hy
  have hsq : (∑ j, u j) ^ 2 = ∑ j, ∑ k, u j * u k := by rw [sq, Finset.sum_mul_sum]
  have f1 : x ^ 2 * ∑ j, ∑ k, 2 * c j * c k / (y j + y k)
      = ∑ j, ∑ k, c j * c k * (2 * x ^ 2 / (y j + y k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have f2 : 4 * x * ∑ j, c j * h j = ∑ j, ∑ k, c j * c k * (2 * x * (h j + h k)) := by
    rw [s1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have f4 : ∑ j, ∑ k, c j * c k * (2 * x ^ 2 / (y j + y k) - 3 * x + 2 * x * (h j + h k))
      = x * ((∑ j, u j) ^ 2 + 2 * x * ∑ j, ∑ k, u j * u k / (y j + y k)) := by
    rw [hsq]
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have h1 := (hxy j).ne'; have h2 := (hxy k).ne'
    have h3 : y j + y k ≠ 0 := by have := hy j; have := hy k; linarith
    simp only [hu, hh]
    field_simp
    ring
  have f5 : ∑ j, ∑ k, c j * c k * (2 * x ^ 2 / (y j + y k) - 3 * x + 2 * x * (h j + h k))
      = ∑ j, ∑ k, c j * c k * (2 * x ^ 2 / (y j + y k)) - ∑ j, ∑ k, c j * c k * (3 * x)
        + ∑ j, ∑ k, c j * c k * (2 * x * (h j + h k)) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hfin : 0 ≤ x * ((∑ j, u j) ^ 2 + 2 * x * ∑ j, ∑ k, u j * u k / (y j + y k)) := by
    positivity
  rw [hc1] at e1
  rw [e1]
  linarith
