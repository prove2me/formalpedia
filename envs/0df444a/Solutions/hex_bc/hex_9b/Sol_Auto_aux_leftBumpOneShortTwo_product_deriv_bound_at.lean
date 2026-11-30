-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_product_deriv_bound_at
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:58:12.808674+00:00
-- url     : https://prove2.me/submissions/5fa7d7b1-9309-4f65-96c2-24e904e03c9b

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(p q : ℝ → ℂ) (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (A B : ℝ) (hA : 0 ≤ A) (_hB : 0 ≤ B) (x : ℝ)
    (hpbound : ∀ i : ℕ, i ≤ 2 → ‖iteratedDeriv i p x‖ ≤ A)
    (hqbound : ∀ i : ℕ, i ≤ 2 → ‖iteratedDeriv i q x‖ ≤ B) :
    ∀ m : ℕ, m ≤ 2 →
      ‖iteratedDeriv m (p * q) x‖ ≤ (2 : ℝ) ^ m * A * B := by
  have hp1 : Differentiable ℝ p := hp.differentiable (by norm_num)
  have hq1 : Differentiable ℝ q := hq.differentiable (by norm_num)
  have hdp : Differentiable ℝ (deriv p) := (hp.iterate_deriv' 1 1).differentiable (by norm_num)
  have hdq : Differentiable ℝ (deriv q) := (hq.iterate_deriv' 1 1).differentiable (by norm_num)
  have d1 : deriv (p * q) = fun y => deriv p y * q y + p y * deriv q y := by
    funext y; exact deriv_mul (hp1 y) (hq1 y)
  have d2 : ∀ y, deriv (deriv (p * q)) y =
      deriv (deriv p) y * q y + 2 * (deriv p y * deriv q y) + p y * deriv (deriv q) y := by
    intro y
    rw [d1]
    show deriv ((deriv p * q) + (p * deriv q)) y = _
    rw [deriv_add ((hdp y).mul (hq1 y)) ((hp1 y).mul (hdq y)), deriv_mul (hdp y) (hq1 y),
      deriv_mul (hp1 y) (hdq y)]
    ring
  have b0 := hpbound 0 (by norm_num); have b1 := hpbound 1 (by norm_num); have b2 := hpbound 2 (by norm_num)
  have c0 := hqbound 0 (by norm_num); have c1 := hqbound 1 (by norm_num); have c2 := hqbound 2 (by norm_num)
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at b0 b1 c0 c1
  rw [iteratedDeriv_succ, iteratedDeriv_one] at b2 c2
  have hB : 0 ≤ ‖q x‖ := norm_nonneg _
  intro m hm
  interval_cases m
  · rw [iteratedDeriv_zero, Pi.mul_apply, norm_mul, pow_zero, one_mul]
    exact mul_le_mul b0 c0 (norm_nonneg _) hA
  · rw [iteratedDeriv_one, d1]
    calc ‖deriv p x * q x + p x * deriv q x‖ ≤ ‖deriv p x‖ * ‖q x‖ + ‖p x‖ * ‖deriv q x‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ A * B + A * B := by gcongr
      _ = 2 ^ 1 * A * B := by ring
  · rw [iteratedDeriv_succ, iteratedDeriv_one, d2]
    calc ‖deriv (deriv p) x * q x + 2 * (deriv p x * deriv q x) + p x * deriv (deriv q) x‖
        ≤ ‖deriv (deriv p) x‖ * ‖q x‖ + 2 * (‖deriv p x‖ * ‖deriv q x‖) + ‖p x‖ * ‖deriv (deriv q) x‖ := by
          refine (norm_add_le _ _).trans ?_
          refine add_le_add ((norm_add_le _ _).trans ?_) (le_of_eq (norm_mul _ _))
          rw [norm_mul, norm_mul, norm_mul]; norm_num
      _ ≤ A * B + 2 * (A * B) + A * B := by gcongr
      _ = 2 ^ 2 * A * B := by ring
