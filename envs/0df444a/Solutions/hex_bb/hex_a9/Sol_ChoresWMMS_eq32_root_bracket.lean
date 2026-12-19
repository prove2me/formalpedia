-- Prove2me | solution 1 for ChoresWMMS.eq32_root_bracket
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:52:25.89524+00:00
-- url     : https://prove2.me/submissions/c7c531be-4ca1-4ba2-b992-97b33f58a961

import Mathlib

open Real

namespace ChoresWMMS.X32

noncomputable def k (y : ℝ) : ℝ := y ^ 2 - (1 + y) * (1 + Real.log y)

lemma k_neg {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : k x < 0 := by
  unfold k
  have hx : 0 < x := by linarith
  have hl : 1 - x⁻¹ ≤ Real.log x := Real.one_sub_inv_le_log_of_pos hx
  have h3 : (1 + x) * (2 - x⁻¹) ≤ (1 + x) * (1 + Real.log x) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : (1 + x) * (2 - x⁻¹) = 2 + 2 * x - 1 - x⁻¹ := by field_simp; ring
  have h5 : x ^ 2 - 2 * x - 1 + x⁻¹ < 0 := by
    have : x * (x ^ 2 - 2 * x - 1 + x⁻¹) = x ^ 3 - 2 * x ^ 2 - x + 1 := by field_simp
    have h6 : x ^ 3 - 2 * x ^ 2 - x + 1 < 0 := by
      nlinarith [mul_nonneg (show 0 ≤ x ^ 2 - 1 by nlinarith) (show 0 ≤ 2 - x by linarith)]
    by_contra hc
    push Not at hc
    nlinarith
  linarith

lemma k_strict {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) : k a < k b := by
  unfold k
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hl : Real.log b - Real.log a ≤ (b - a) / a := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    have e : b / a - 1 = (b - a) / a := by field_simp
    linarith
  have hla : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos ha0
  have hd : 0 < b - a := by linarith
  set q := (b - a) / a with hq
  have hq0 : 0 < q := div_pos hd ha0
  have hqa : q * a = b - a := by rw [hq]; field_simp
  -- k b - k a = (b-a)(a+b) - (b-a) - (1+b)(log b - log a) - (b-a) log a
  have key : (b ^ 2 - (1 + b) * (1 + Real.log b)) - (a ^ 2 - (1 + a) * (1 + Real.log a)) =
      (b - a) * (a + b) - (b - a) - (1 + b) * (Real.log b - Real.log a) - (b - a) * Real.log a := by ring
  have h1 : (1 + b) * (Real.log b - Real.log a) ≤ (1 + b) * q :=
    mul_le_mul_of_nonneg_left hl (by linarith)
  have h2 : (b - a) * Real.log a ≤ (b - a) * (a - 1) := mul_le_mul_of_nonneg_left hla hd.le
  -- (1+b) q = (b-a)(1+b)/a ; need (b-a)[(a+b) - 1 - (a-1)] > (1+b) q = (b-a)(1+b)/a
  have h3 : (1 + b) * q * a = (b - a) * (1 + b) := by rw [mul_assoc, mul_comm q a, ← mul_assoc]; nlinarith [hqa]
  have h4 : (1 + b) * q < (b - a) * b := by
    have hab' : 1 + b < b * a := by nlinarith
    have : (b - a) * (1 + b) < (b - a) * (b * a) := mul_lt_mul_of_pos_left hab' hd
    nlinarith
  nlinarith

lemma log_lower {x : ℝ} (hx : 0 < x) : 2 - 2.7182818286 / x ≤ Real.log x := by
  have he := Real.exp_one_lt_d9
  have hy : 0 < x / Real.exp 1 := div_pos hx (Real.exp_pos 1)
  have h := Real.one_sub_inv_le_log_of_pos hy
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp, inv_div] at h
  have : Real.exp 1 / x ≤ 2.7182818286 / x := div_le_div_of_nonneg_right he.le hx.le
  linarith

lemma log_upper {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2.7182818283 := by
  have he := Real.exp_one_gt_d9
  have hy : 0 < x / Real.exp 1 := div_pos hx (Real.exp_pos 1)
  have h := Real.log_le_sub_one_of_pos hy
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  have : x / Real.exp 1 ≤ x / 2.7182818283 := div_le_div_of_nonneg_left hx.le (by norm_num) he.le
  linarith

end ChoresWMMS.X32

open ChoresWMMS.X32

theorem solution (x : ℝ) (hx : 1 < x) (h : x ^ 2 = (1 + x) * (1 + Real.log x)) :
    2.74 < x ∧ x < 2.745 := by
  have hk : k x = 0 := by unfold k; linarith
  have ka : k 2.74 < 0 := by
    unfold k
    have := log_lower (show (0:ℝ) < 2.74 by norm_num)
    norm_num at this ⊢
    nlinarith
  have kb : 0 < k 2.745 := by
    unfold k
    have := log_upper (show (0:ℝ) < 2.745 by norm_num)
    norm_num at this ⊢
    nlinarith
  constructor
  · by_contra hc
    push Not at hc
    rcases le_or_gt x 2 with h2 | h2
    · have := k_neg hx.le h2; linarith
    · rcases eq_or_lt_of_le hc with e | e
      · rw [e] at hk; linarith
      · have := k_strict h2.le e; linarith
  · by_contra hc
    push Not at hc
    rcases eq_or_lt_of_le hc with e | e
    · rw [← e] at hk; linarith
    · have := k_strict (by norm_num) e; linarith
