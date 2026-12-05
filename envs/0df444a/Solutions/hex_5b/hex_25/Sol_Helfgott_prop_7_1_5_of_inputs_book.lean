-- Prove2me | solution 1 for Helfgott.prop_7_1_5_of_inputs_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-05T11:05:43.96546+00:00
-- url     : https://prove2.me/submissions/7a42bf7a-1f7f-4d85-9f5e-1d29515ef54c

import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Mathlib

open Real MeasureTheory
open ArithmeticFunction (vonMangoldt)
open scoped BigOperators Classical

theorem solution {x : ℝ} (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (h1 : |(∑' n : ℕ, vonMangoldt n * Real.log n * Helfgott.etaPlus ((n : ℝ) / x) ^ 2) -
        x * ∫ t in Set.Ioi 0, Helfgott.etaPlus t ^ 2 * Real.log (x * t)| ≤
      1e-8 * (x * Real.log x))
    (h2 : |(∫ t in Set.Ioi 0, Helfgott.etaPlus t ^ 2 * Real.log (x * t)) -
        (0.640206 * Real.log x - 0.021095)| ≤
      1.95e-6 * Real.log x + 5.3e-7) :
    ∃ E₂ : ℝ, |E₂| ≤ 2e-6 + 366.91 / √x ∧
      ∑' n : ℕ, vonMangoldt n * Real.log n * Helfgott.etaPlus ((n : ℝ) / x) ^ 2 =
        0.640206 * x * Real.log x - 0.021095 * x + E₂ * x * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hx1e12 : (1e12 : ℝ) ≤ x := by linarith
  have hlog_const : (27 : ℝ) ≤ Real.log (1e12 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have he : Real.exp 27 = Real.exp 1 ^ 27 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    calc
      Real.exp 1 ^ 27 ≤ (2.7182818286 : ℝ) ^ 27 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 27
      _ ≤ 1e12 := by norm_num
  have hlx : (27 : ℝ) ≤ Real.log x :=
    hlog_const.trans (Real.log_le_log (by norm_num) hx1e12)
  have hlx0 : 0 < Real.log x := by linarith
  have hxl : 0 < x * Real.log x := mul_pos hx0 hlx0
  set S : ℝ := ∑' n : ℕ, vonMangoldt n * Real.log n * Helfgott.etaPlus ((n : ℝ) / x) ^ 2
  set I : ℝ := ∫ t in Set.Ioi 0, Helfgott.etaPlus t ^ 2 * Real.log (x * t)
  refine ⟨(S - (0.640206 * x * Real.log x - 0.021095 * x)) / (x * Real.log x), ?_, ?_⟩
  · rw [abs_div, abs_of_pos hxl, div_le_iff₀ hxl]
    have e : S - (0.640206 * x * Real.log x - 0.021095 * x) =
        (S - x * I) + x * (I - (0.640206 * Real.log x - 0.021095)) := by ring
    rw [e]
    have h4 : |x * (I - (0.640206 * Real.log x - 0.021095))| ≤
        x * (1.95e-6 * Real.log x + 5.3e-7) := by
      rw [abs_mul, abs_of_pos hx0]
      exact mul_le_mul_of_nonneg_left h2 hx0.le
    have h5 : x * (1.95e-6 * Real.log x + 5.3e-7) ≤
        (1.95e-6 + 2e-8) * (x * Real.log x) := by
      have : 5.3e-7 ≤ 2e-8 * Real.log x := by nlinarith
      nlinarith
    have h7 : (1e-8 : ℝ) + (1.95e-6 + 2e-8) ≤ 2e-6 + 366.91 / √x := by
      have : 0 ≤ 366.91 / √x := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
      linarith
    calc
      |S - x * I + x * (I - (0.640206 * Real.log x - 0.021095))|
          ≤ |S - x * I| + |x * (I - (0.640206 * Real.log x - 0.021095))| := by
              simpa using (abs_add_le (S - x * I)
                (x * (I - (0.640206 * Real.log x - 0.021095))))
        _ ≤ 1e-8 * (x * Real.log x) + (1.95e-6 + 2e-8) * (x * Real.log x) := by
            linarith
        _ = (1e-8 + (1.95e-6 + 2e-8)) * (x * Real.log x) := by ring
        _ ≤ (2e-6 + 366.91 / √x) * (x * Real.log x) :=
            mul_le_mul_of_nonneg_right h7 hxl.le
  · have hxlog : x * Real.log x ≠ 0 := ne_of_gt hxl
    field_simp [hxlog]
    ring
