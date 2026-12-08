-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.uniform_grid_left_quadrature_error
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:21:12.465784+00:00
-- url     : https://prove2.me/submissions/cdadaa5b-e436-420c-8635-9045d368bed7

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false

theorem solution (g : ℝ → ℝ) (h ε : ℝ) (N : ℕ) (hh : 0 ≤ h)
    (hi : ∀ i < N, IntervalIntegrable g volume (i*h) ((i+1 : ℕ)*h))
    (hosc : ∀ i < N, ∀ y ∈ Icc ((i : ℝ)*h) (((i+1 : ℕ) : ℝ)*h),
      |g y - g (i*h)| ≤ ε) :
    |(∫ y in (0 : ℝ)..(N*h), g y) - h * ∑ i ∈ Finset.range N, g (i*h)| ≤
      (N : ℝ)*h*ε := by
  have H := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ => (i : ℝ)*h) hi
  simp only [Nat.cast_zero, zero_mul] at H
  rw [← H, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range N,
        |(∫ y in (i : ℝ)*h..(((i+1 : ℕ) : ℝ)*h), g y) - h*g (i*h)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range N, ε * h := by
      apply Finset.sum_le_sum
      intro i hi'
      have hiN := Finset.mem_range.mp hi'
      have hspan : (((i+1 : ℕ) : ℝ)*h) - (i : ℝ)*h = h := by rw [Nat.cast_succ]; ring
      have horder : (i : ℝ)*h ≤ (((i+1 : ℕ) : ℝ)*h) :=
        sub_nonneg.mp (by simpa only [hspan] using hh)
      have hconst : (∫ _y in (i : ℝ)*h..(((i+1 : ℕ) : ℝ)*h), g (i*h)) = h*g (i*h) := by
        rw [intervalIntegral.integral_const, hspan, smul_eq_mul]
      rw [← hconst, ← intervalIntegral.integral_sub (hi i hiN) intervalIntegrable_const]
      simpa only [Real.norm_eq_abs, hspan, abs_of_nonneg hh] using
        (intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun y => g y - g (i*h)) (C := ε)
          (a := (i : ℝ)*h) (b := (((i+1 : ℕ) : ℝ)*h)) (by
            intro y hy
            rw [uIoc_of_le horder] at hy
            simpa only [Real.norm_eq_abs] using hosc i hiN y ⟨hy.1.le, hy.2⟩))
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
