-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_bridge_ratio_book_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T01:51:26.688702+00:00
-- url     : https://prove2.me/submissions/9a0b1858-bfa5-4a61-8745-659af13d56f2

import Mathlib
import Theorems.hex_4d.hex_4f.Thm_Helfgott_div_totient_lt_book
open Real Finset

theorem solution (z : ℝ) (q : ℕ)
    (hz : 2.16e20 ≤ z) (hq1 : 1 ≤ q) (hqT : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6) :
    (q : ℝ) / (Nat.totient q : ℝ) ≤ 1.948 * Real.log (Real.log (z ^ (1 / 3 : ℝ))) + 1 := by
  set T : ℝ := z ^ (1 / 3 : ℝ) with hTdef
  -- T ≥ 6e6 from (6e6)^3 = 2.16e20 ≤ z and T^3 = z
  have hT6 : 6e6 ≤ T := by
    have hz0 : 0 < z := by positivity
    have hc : (T : ℝ) ^ 3 = z := by
      rw [hTdef]
      -- (z^(1/3))^3 = z^(1/3 * 3) = z^1 = z
      have hz0' : 0 < z := by positivity
      simpa [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num] using
        (Real.rpow_inv_natCast_pow (x := z) (n := 3) hz0'.le (by norm_num))
    have hkey : (6e6 : ℝ) ^ 3 ≤ T ^ 3 := by rw [hc]; norm_num; linarith
    by_contra hT
    push_neg at hT
    have hdiff : (0 : ℝ) < (6e6 : ℝ) ^ 3 - T ^ 3 := by
      have hsub : (0 : ℝ) < 6e6 - T := by linarith
      have hexpand : (6e6 : ℝ) ^ 3 - T ^ 3 = (6e6 - T) * ((6e6 : ℝ) ^ 2 + 6e6 * T + T ^ 2) := by ring
      have hq : (0 : ℝ) < (6e6 : ℝ) ^ 2 + 6e6 * T + T ^ 2 := by
        have hnn : (0 : ℝ) ≤ (6e6 : ℝ) ^ 2 + 6e6 * T + T ^ 2 := by
          nlinarith [sq_nonneg (6e6 - T)]
        nlinarith [sq_nonneg (6e6 - T), sq_nonneg T]
      rw [hexpand]; exact mul_pos hsub hq
    linarith
  -- numeric: e^γ ≤ 1.948
  have hexpγ : Real.exp Real.eulerMascheroniConstant ≤ 1.948 := by
    have h1 : Real.exp Real.eulerMascheroniConstant ≤ Real.exp (2 / 3) :=
      Real.exp_le_exp.2 eulerMascheroniConstant_lt_two_thirds.le
    have he := Real.exp_one_lt_d9
    have h2 : Real.exp (2 / 3 : ℝ) ^ 3 ≤ 1.948 ^ 3 := by
      rw [← Real.exp_nat_mul]
      calc Real.exp ((3 : ℕ) * (2 / 3 : ℝ)) = Real.exp 1 ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 2.7182818286 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 2
        _ ≤ 1.948 ^ 3 := by norm_num
    have h3 : Real.exp (2 / 3 : ℝ) ≤ 1.948 :=
      le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h2
    linarith
  -- log log (T/6) ≥ 2.50637
  have hloglogT6 : 2.50637 ≤ Real.log (Real.log (T / 6)) := by
    have he := Real.exp_one_lt_d9
    have h1 : Real.exp 12.3 ≤ 1e6 := by
      have e : Real.exp 12.3 = Real.exp 1 ^ 12 * Real.exp 0.3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      have h3 : Real.exp 0.3 ≤ 1.36 := by
        have h := Real.exp_bound' (x := 0.3) (by norm_num) (by norm_num) (n := 3) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
      have h12 : Real.exp 1 ^ 12 ≤ 2.7182818286 ^ 12 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 12
      rw [e]
      calc Real.exp 1 ^ 12 * Real.exp 0.3 ≤ 2.7182818286 ^ 12 * 1.36 :=
            mul_le_mul h12 h3 (Real.exp_pos _).le (by positivity)
        _ ≤ 1e6 := by norm_num
    have h2 : Real.exp 2.50637 ≤ 12.3 := by
      have e : Real.exp 2.50637 = Real.exp 1 ^ 2 * Real.exp 0.50637 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      have h3 : Real.exp 0.50637 ≤ 1.6594 := by
        have h := Real.exp_bound' (x := 0.50637) (by norm_num) (by norm_num) (n := 5) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
      have h12 : Real.exp 1 ^ 2 ≤ 2.7182818286 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 2
      rw [e]
      calc Real.exp 1 ^ 2 * Real.exp 0.50637 ≤ 2.7182818286 ^ 2 * 1.6594 :=
            mul_le_mul h12 h3 (Real.exp_pos _).le (by positivity)
        _ ≤ 12.3 := by norm_num
    have h66 : (1e6 : ℝ) ≤ T / 6 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
      have h6 : (1e6 : ℝ) * 6 = 6e6 := by norm_num
      nlinarith
    have he126 : Real.exp 12.3 ≤ T / 6 := le_trans h1 h66
    have hl : 12.3 ≤ Real.log (T / 6) :=
      (Real.le_log_iff_exp_le (by positivity)).2 he126
    have he25 : Real.exp 2.50637 ≤ Real.log (T / 6) := le_trans h2 hl
    have hlpos : 0 < Real.log (T / 6) := lt_of_lt_of_le (Real.exp_pos 2.50637) he25
    exact (Real.le_log_iff_exp_le hlpos).2 he25
  -- main: div_totient_lt_book at r := T/6
  have h36 : (3 : ℝ) ≤ T / 6 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
    have : (3 : ℝ) * 6 = 18 := by norm_num
    have h18 : (18 : ℝ) ≤ T := by
      have hT6' : (6e6 : ℝ) ≤ T := hT6
      have h18' : (18 : ℝ) ≤ 6e6 := by norm_num
      linarith
    linarith
  have hd := Helfgott.div_totient_lt_book hq1 h36 hqT
  -- transfer: e^γ·LL(T/6) ≤ 1.948·LL(T), 2.50637/LL(T/6) ≤ 1
  have hLLT6 : 0 < Real.log (Real.log (T / 6)) := by
    have : (2.50637 : ℝ) ≤ Real.log (Real.log (T / 6)) := hloglogT6
    linarith
  have hLLT6le : Real.log (Real.log (T / 6)) ≤ Real.log (Real.log T) := by
    -- T/6 ≤ T since T > 0
    have hT0 : 0 < T := by
      have h6 : (0 : ℝ) < 6e6 := by norm_num
      exact lt_of_lt_of_le h6 hT6
    have hT66 : T / 6 ≤ T := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
      have hkey : T ≤ T * 6 := by
        calc T = T * 1 := by ring
          _ ≤ T * 6 := by exact mul_le_mul_of_nonneg_left (by norm_num) hT0.le
      have hcancel : T / 6 * 6 = T := by field_simp
      linarith
    -- log monotone twice
    have h66pos : 0 < T / 6 := by positivity
    have hlog66 : Real.log (T / 6) ≤ Real.log T := Real.log_le_log h66pos hT66
    have hlog66pos : 0 < Real.log (T / 6) := by
      have h66ge : (1 : ℝ) < T / 6 := by
        have h36' : (3 : ℝ) ≤ T / 6 := h36
        linarith
      exact Real.log_pos (by linarith : (1 : ℝ) < T / 6)
    have hlogTpos : 0 < Real.log T := by
      have hT1 : (1 : ℝ) < T := by
        have h6 : (6e6 : ℝ) ≤ T := hT6
        have h1 : (1 : ℝ) < 6e6 := by norm_num
        linarith
      exact Real.log_pos (by linarith : (1 : ℝ) < T)
    exact Real.log_le_log hlog66pos hlog66
  have hterm1 : Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (T / 6)) ≤
      1.948 * Real.log (Real.log T) :=
    le_trans (mul_le_mul_of_nonneg_right hexpγ hLLT6.le)
      (mul_le_mul_of_nonneg_left hLLT6le (by norm_num))
  have hterm2 : 2.50637 / Real.log (Real.log (T / 6)) ≤ 1 := by
    rw [div_le_one hLLT6]; exact hloglogT6
  have hfinal : Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (T / 6)) +
      2.50637 / Real.log (Real.log (T / 6)) ≤ 1.948 * Real.log (Real.log T) + 1 := by
    linarith
  exact le_of_lt (lt_of_lt_of_le hd hfinal)
