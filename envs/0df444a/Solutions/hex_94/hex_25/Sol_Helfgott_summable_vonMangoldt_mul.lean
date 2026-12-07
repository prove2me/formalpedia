-- Prove2me | solution 1 for Helfgott.summable_vonMangoldt_mul
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-07T13:38:37.145971+00:00
-- url     : https://prove2.me/submissions/bfd4e722-0cd9-4fb8-9582-9f0fa1c136bd

import Mathlib
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

open MeasureTheory
open scoped BigOperators
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_le_log)
open scoped ArithmeticFunction.vonMangoldt

theorem exp_neg_sq_le (c t : ℝ) (hc : 0 < c) :
    Real.exp (-c * t ^ 2) ≤ Real.exp (1 / (4 * c)) * Real.exp (-t) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have : 0 ≤ c * (t - 1 / (2 * c)) ^ 2 := by positivity
  have e : c * (t - 1 / (2 * c)) ^ 2 = c * t ^ 2 - t + 1 / (4 * c) := by
    field_simp
    ring
  linarith

theorem solution {η : ℝ → ℝ} {x C c : ℝ} {k : ℕ} (hx : 0 < x) (hc : 0 < c)
    (hη : ∀ t, 0 ≤ t → |η t| ≤ C * t ^ k * Real.exp (-c * t ^ 2)) :
    Summable fun n : ℕ => ‖((ArithmeticFunction.vonMangoldt n * η (n / x) : ℝ) : ℂ)‖ := by
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul (k + 1) (inv_pos.2 hx)).mul_left
    (|C| * (x⁻¹) ^ k * Real.exp (1 / (4 * c)))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg vonMangoldt_nonneg]
  have ht : (0:ℝ) ≤ n / x := by positivity
  have hΛ : Λ n ≤ n := vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg n))
  calc Λ n * |η (n / x)| ≤ n * (|C| * (n / x) ^ k * (Real.exp (1 / (4 * c)) * Real.exp (-(n / x)))) := by
        refine mul_le_mul hΛ ((hη _ ht).trans ?_) (abs_nonneg _) (Nat.cast_nonneg n)
        refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
          (exp_neg_sq_le c _ hc) (Real.exp_pos _).le (by positivity)
    _ = _ := by
        rw [div_eq_mul_inv, mul_pow, neg_mul, mul_comm (x⁻¹) (n : ℝ)]
        ring
