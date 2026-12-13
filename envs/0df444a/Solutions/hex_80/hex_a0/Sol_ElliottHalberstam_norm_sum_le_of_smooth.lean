-- Prove2me | solution 1 for ElliottHalberstam.norm_sum_le_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:13:50.574784+00:00
-- url     : https://prove2.me/submissions/fccc92a7-b0eb-4e07-8c6a-a2c9f16b80c7

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums

section
open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

theorem mul_smoothSum (b : ℕ → ℂ) {y : ℝ} (hy : 0 < y) :
    (y : ℂ) * smoothSum b y = ∑ n ∈ Ioc 0 ⌊y⌋₊, b n * ((y : ℂ) - n) := by
  rw [smoothSum, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  push_cast
  field_simp

end ElliottHalberstam
end

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam
theorem solution (b : ℕ → ℂ) {y h β : ℝ} (hy : 0 < y) (hh : 0 < h) (hβ0 : 0 ≤ β)
    (hβ : ∀ n ∈ Ioc ⌊y⌋₊ ⌊y + h⌋₊, ‖b n‖ ≤ β) :
    ‖∑ n ∈ Ioc 0 ⌊y⌋₊, b n‖
      ≤ ((y + h) * ‖smoothSum b (y + h)‖ + y * ‖smoothSum b y‖) / h + (h + 1) * β := by
  have hyh : 0 < y + h := by linarith
  have hNN : ⌊y⌋₊ ≤ ⌊y + h⌋₊ := Nat.floor_le_floor (by linarith)
  set N := ⌊y⌋₊ with hN
  set N' := ⌊y + h⌋₊ with hN'
  set R : ℂ := ∑ n ∈ Ioc N N', b n * (((y + h : ℝ) : ℂ) - n) with hR
  have hid : (h : ℂ) * ∑ n ∈ Ioc 0 N, b n
      = ((y + h : ℝ) : ℂ) * smoothSum b (y + h) - (y : ℂ) * smoothSum b y - R := by
    rw [mul_smoothSum b hyh, mul_smoothSum b hy, ← hN, ← hN',
      ← sum_Ioc_consecutive _ (Nat.zero_le N) hNN, hR, add_sub_right_comm,
      add_sub_cancel_right, ← sum_sub_distrib,
      mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    push_cast; ring
  have hcard : ((N' : ℝ) - N) ≤ h + 1 := by
    have h1 : (N' : ℝ) ≤ y + h := Nat.floor_le hyh.le
    have h2 : y < N + 1 := Nat.lt_floor_add_one y
    linarith
  have hRle : ‖R‖ ≤ (h + 1) * β * h := by
    calc ‖R‖ ≤ ∑ n ∈ Ioc N N', β * h := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun n hn ↦ ?_)
          rw [norm_mul]
          have hn' := mem_Ioc.1 hn
          have h1 : (n : ℝ) ≤ y + h :=
            (Nat.cast_le.2 hn'.2).trans (Nat.floor_le hyh.le)
          have h2 : y < n := by
            have := Nat.lt_floor_add_one y
            have h3 : ((N + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hn'.1
            push_cast at h3; linarith
          have h3 : ‖((y + h : ℝ) : ℂ) - n‖ ≤ h := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (by linarith)]
            linarith
          exact mul_le_mul (hβ n hn) h3 (norm_nonneg _) hβ0
      _ = ((N' : ℝ) - N) * (β * h) := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hNN]
      _ ≤ (h + 1) * (β * h) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (h + 1) * β * h := by ring
  have hnorm : h * ‖∑ n ∈ Ioc 0 N, b n‖
      ≤ (y + h) * ‖smoothSum b (y + h)‖ + y * ‖smoothSum b y‖ + (h + 1) * β * h := by
    have h1 : ‖(h : ℂ) * ∑ n ∈ Ioc 0 N, b n‖ = h * ‖∑ n ∈ Ioc 0 N, b n‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    rw [← h1, hid]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) hRle)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hyh]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
  rw [div_add' _ _ _ hh.ne', le_div_iff₀ hh]
  linarith
