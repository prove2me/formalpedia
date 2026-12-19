-- Prove2me | solution 1 for ChoresWMMS.eq32_root_precise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:20:28.995115+00:00
-- url     : https://prove2.me/submissions/5426ba62-ca17-40b6-b4cc-57ae9dd8d90a

import Mathlib

open Real Finset

namespace ChoresWMMS.X32P

lemma log1p_bounds (u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1) :
    u - u^2/2 + u^3/3 - u^4/4 + u^5/5 - u^6/6 - u^7/(1-u) ≤ Real.log (1 + u) ∧
    Real.log (1 + u) ≤ u - u^2/2 + u^3/3 - u^4/4 + u^5/5 - u^6/6 + u^7/(1-u) := by
  have hab : |(-u)| < 1 := by rw [abs_neg, abs_of_nonneg h0]; exact h1
  have h := abs_log_sub_add_sum_range_le hab 6
  rw [abs_neg, abs_of_nonneg h0, sub_neg_eq_add] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  obtain ⟨hl, hr⟩ := abs_le.mp h
  norm_num at hl hr
  constructor
  · ring_nf at hl hr ⊢; linarith
  · ring_nf at hl hr ⊢; linarith

lemma e_bounds : (363916618873 / 133877442384 : ℝ) - 1 / 10 ^ 20 ≤ Real.exp 1 ∧
    Real.exp 1 ≤ (363916618873 / 133877442384 : ℝ) + 1 / 10 ^ 20 := by
  have := Real.exp_one_near_20
  obtain ⟨h1, h2⟩ := abs_le.mp this
  constructor <;> linarith

/-- Lower bound on `log a` via `log a = 1 + log (a / e)`. -/
lemma log_lower (a u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1)
    (hau : (1 + u) * ((363916618873 / 133877442384 : ℝ) + 1 / 10 ^ 20) ≤ a) :
    1 + (u - u^2/2 + u^3/3 - u^4/4 + u^5/5 - u^6/6 - u^7/(1-u)) ≤ Real.log a := by
  have he := e_bounds.2
  have hepos := Real.exp_pos 1
  have hu1 : 0 < 1 + u := by linarith
  have hle : 1 + u ≤ a / Real.exp 1 := by
    rw [le_div_iff₀ hepos]
    have := mul_le_mul_of_nonneg_left he hu1.le
    linarith
  have ha : 0 < a / Real.exp 1 := lt_of_lt_of_le hu1 hle
  have hapos : 0 < a := by
    have := div_pos_iff.mp ha
    rcases this with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · linarith
  have hlog : Real.log (1 + u) ≤ Real.log (a / Real.exp 1) := Real.log_le_log hu1 hle
  rw [Real.log_div hapos.ne' hepos.ne', Real.log_exp] at hlog
  have := (log1p_bounds u h0 h1).1
  linarith

lemma log_upper (b u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1)
    (hbu : b ≤ (1 + u) * ((363916618873 / 133877442384 : ℝ) - 1 / 10 ^ 20)) (hb : 0 < b) :
    Real.log b ≤ 1 + (u - u^2/2 + u^3/3 - u^4/4 + u^5/5 - u^6/6 + u^7/(1-u)) := by
  have he := e_bounds.1
  have hepos := Real.exp_pos 1
  have hu1 : 0 < 1 + u := by linarith
  have hle : b / Real.exp 1 ≤ 1 + u := by
    rw [div_le_iff₀ hepos]
    have := mul_le_mul_of_nonneg_left he hu1.le
    linarith
  have hb' : 0 < b / Real.exp 1 := div_pos hb hepos
  have hlog : Real.log (b / Real.exp 1) ≤ Real.log (1 + u) := Real.log_le_log hb' hle
  rw [Real.log_div hb.ne' hepos.ne', Real.log_exp] at hlog
  have := (log1p_bounds u h0 h1).2
  linarith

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
  have hqa : q * a = b - a := by rw [hq]; field_simp
  have key : (b ^ 2 - (1 + b) * (1 + Real.log b)) - (a ^ 2 - (1 + a) * (1 + Real.log a)) =
      (b - a) * (a + b) - (b - a) - (1 + b) * (Real.log b - Real.log a) - (b - a) * Real.log a := by
    ring
  have h1 : (1 + b) * (Real.log b - Real.log a) ≤ (1 + b) * q :=
    mul_le_mul_of_nonneg_left hl (by linarith)
  have h2 : (b - a) * Real.log a ≤ (b - a) * (a - 1) := mul_le_mul_of_nonneg_left hla hd.le
  have h4 : (1 + b) * q < (b - a) * b := by
    have hab' : 1 + b < b * a := by nlinarith
    have : (b - a) * (1 + b) < (b - a) * (b * a) := mul_lt_mul_of_pos_left hab' hd
    nlinarith
  nlinarith

/-- Root bracket for eq. (32) to `5·10⁻¹³`. -/
lemma root_bracket (x : ℝ) (hx : 1 < x) (h : x ^ 2 = (1 + x) * (1 + Real.log x)) :
    (2.7410259189057 : ℝ) < x ∧ x < 2.7410259189062 := by
  have hk : k x = 0 := by unfold k; linarith
  have ka : k 2.7410259189057 < 0 := by
    have hl := log_lower 2.7410259189057 0.008367083283468094 (by norm_num) (by norm_num) (by norm_num)
    unfold k
    have : (2.7410259189057 : ℝ) ^ 2 <
        (1 + 2.7410259189057) * (1 + (1 + ((0.008367083283468094 : ℝ) - 0.008367083283468094 ^ 2 / 2 +
          0.008367083283468094 ^ 3 / 3 - 0.008367083283468094 ^ 4 / 4 + 0.008367083283468094 ^ 5 / 5 -
          0.008367083283468094 ^ 6 / 6 - 0.008367083283468094 ^ 7 / (1 - 0.008367083283468094)))) := by
      norm_num
    have := mul_le_mul_of_nonneg_left (add_le_add_left hl 1) (show (0 : ℝ) ≤ 1 + 2.7410259189057 by norm_num)
    linarith
  have kb : 0 < k 2.7410259189062 := by
    have hl := log_upper 2.7410259189062 0.008367083283652035 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    unfold k
    have : (1 + 2.7410259189062) * (1 + (1 + ((0.008367083283652035 : ℝ) - 0.008367083283652035 ^ 2 / 2 +
          0.008367083283652035 ^ 3 / 3 - 0.008367083283652035 ^ 4 / 4 + 0.008367083283652035 ^ 5 / 5 -
          0.008367083283652035 ^ 6 / 6 + 0.008367083283652035 ^ 7 / (1 - 0.008367083283652035)))) <
        (2.7410259189062 : ℝ) ^ 2 := by
      norm_num
    have := mul_le_mul_of_nonneg_left (add_le_add_left hl 1) (show (0 : ℝ) ≤ 1 + 2.7410259189062 by norm_num)
    linarith
  have hx2 : 2 < x := by
    by_contra hc; push Not at hc
    have := k_neg hx.le hc; linarith
  constructor
  · by_contra hc; push Not at hc
    rcases eq_or_lt_of_le hc with e | e
    · rw [e] at hk; linarith
    · have := k_strict hx2.le e; linarith
  · by_contra hc; push Not at hc
    rcases eq_or_lt_of_le hc with e | e
    · rw [← e] at hk; linarith
    · have := k_strict (by norm_num) e; linarith

end ChoresWMMS.X32P

open ChoresWMMS.X32P

theorem solution (x : ℝ) (hx : 1 < x) (h : x ^ 2 = (1 + x) * (1 + Real.log x)) :
    (2.7410259189057 : ℝ) < x ∧ x < 2.7410259189062 :=
  root_bracket x hx h
