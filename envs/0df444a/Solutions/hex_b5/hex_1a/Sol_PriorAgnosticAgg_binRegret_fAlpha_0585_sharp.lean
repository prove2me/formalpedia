-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_fAlpha_0585_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:36:42.503201+00:00
-- url     : https://prove2.me/submissions/227834e8-3b63-4144-892c-50bbb5a7a5af

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg

lemma rpow_117_200_eq (r : ℝ) (hr : 0 < r) : (r ^ ((117:ℝ) / 200)) ^ (200:ℕ) = r ^ (117:ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num

lemma rpow_lb (r c : ℝ) (hr : 0 < r) (hc : 0 ≤ c) (h : c ^ 200 ≤ r ^ 117) : c ≤ r ^ ((117:ℝ) / 200) := by
  rw [← pow_le_pow_iff_left₀ hc (Real.rpow_nonneg hr.le _) (by norm_num : (200:ℕ) ≠ 0),
    rpow_117_200_eq r hr]; exact h

lemma rpow_ub (r c : ℝ) (hr : 0 < r) (hc : 0 ≤ c) (h : r ^ 117 ≤ c ^ 200) : r ^ ((117:ℝ) / 200) ≤ c := by
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hr.le _) hc (by norm_num : (200:ℕ) ≠ 0),
    rpow_117_200_eq r hr]; exact h

theorem sharp32_main : 0.025511 ≤ binRegret (fAlpha 0.585) (211/1000) 1 (567/1000) (259/1000) 1 (259/1000) 1 := by
  have hA0 := rpow_lb (12640569 / 84380431) (3293684964 / 10 ^ 10) (by norm_num) (by norm_num) (by norm_num)
  have hA1 := rpow_ub (12640569 / 84380431) (3293684965 / 10 ^ 10) (by norm_num) (by norm_num) (by norm_num)
  have hC0 := rpow_lb (789 / 211) (21631409081 / 10 ^ 10) (by norm_num) (by norm_num) (by norm_num)
  have hC1 := rpow_ub (789 / 211) (21631409082 / 10 ^ 10) (by norm_num) (by norm_num) (by norm_num)
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg, fAlpha]
  generalize (12640569 / 84380431 : ℝ) ^ ((117:ℝ) / 200) = A at hA0 hA1 ⊢
  generalize (789 / 211 : ℝ) ^ ((117:ℝ) / 200) = C at hC0 hC1 ⊢
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) hA0
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) hC0
  -- term 1: decreasing in A, below the target
  have t1 : (1 + A * A)⁻¹ ≤ (1 + (3293684964 / 10 ^ 10) * (3293684964 / 10 ^ 10))⁻¹ := by
    gcongr
  have t1' : ((1 + (3293684964 / 10 ^ 10 : ℝ) * (3293684964 / 10 ^ 10))⁻¹ - 81875531629 / 85149439000) ^ 2 ≤
      ((1 + A * A)⁻¹ - 81875531629 / 85149439000) ^ 2 := by
    have : (1 + (3293684964 / 10 ^ 10 : ℝ) * (3293684964 / 10 ^ 10))⁻¹ - 81875531629 / 85149439000 ≤ 0 := by
      norm_num
    nlinarith
  have t2 : (1 + (3293684965 / 10 ^ 10) * (21631409082 / 10 ^ 10))⁻¹ ≤ (1 + A * C)⁻¹ := by
    gcongr
  have t2b : (1 + (21631409082 / 10 ^ 10) * (3293684965 / 10 ^ 10))⁻¹ ≤ (1 + C * A)⁻¹ := by
    gcongr
  have t2' : ((1 + (3293684965 / 10 ^ 10 : ℝ) * (21631409082 / 10 ^ 10))⁻¹ - 211 / 1000) ^ 2 ≤
      ((1 + A * C)⁻¹ - 211 / 1000) ^ 2 := by
    have : 0 ≤ (1 + (3293684965 / 10 ^ 10 : ℝ) * (21631409082 / 10 ^ 10))⁻¹ - 211 / 1000 := by norm_num
    nlinarith
  have t2b' : ((1 + (21631409082 / 10 ^ 10 : ℝ) * (3293684965 / 10 ^ 10))⁻¹ - 211 / 1000) ^ 2 ≤
      ((1 + C * A)⁻¹ - 211 / 1000) ^ 2 := by
    have : 0 ≤ (1 + (21631409082 / 10 ^ 10 : ℝ) * (3293684965 / 10 ^ 10))⁻¹ - 211 / 1000 := by norm_num
    nlinarith
  have t3 : (1 + C * C)⁻¹ ≤ (1 + (21631409081 / 10 ^ 10) * (21631409081 / 10 ^ 10))⁻¹ := by
    gcongr
  have t3' : ((1 + (21631409081 / 10 ^ 10 : ℝ) * (21631409081 / 10 ^ 10))⁻¹ - 211 / 1000) ^ 2 ≤
      ((1 + C * C)⁻¹ - 211 / 1000) ^ 2 := by
    have : (1 + (21631409081 / 10 ^ 10 : ℝ) * (21631409081 / 10 ^ 10))⁻¹ - 211 / 1000 ≤ 0 := by norm_num
    nlinarith
  have key : (25511 / 1000000 : ℝ) ≤
      596046073 / 1000000000 * ((1 + (3293684964 / 10 ^ 10 : ℝ) * (3293684964 / 10 ^ 10))⁻¹ - 81875531629 / 85149439000) ^ 2
      + 83100927 / 1000000000 * ((1 + (3293684965 / 10 ^ 10 : ℝ) * (21631409082 / 10 ^ 10))⁻¹ - 211 / 1000) ^ 2
      + (83100927 / 1000000000 * ((1 + (21631409082 / 10 ^ 10 : ℝ) * (3293684965 / 10 ^ 10))⁻¹ - 211 / 1000) ^ 2
      + 237752073 / 1000000000 * ((1 + (21631409081 / 10 ^ 10 : ℝ) * (21631409081 / 10 ^ 10))⁻¹ - 211 / 1000) ^ 2) := by
    norm_num
  linarith

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    0.025511 ≤ binRegret (fAlpha 0.585) (211/1000) 1 (567/1000) (259/1000) 1 (259/1000) 1 :=
  sharp32_main

