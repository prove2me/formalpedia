-- Prove2me | solution 1 for Helfgott.div_totient_lt_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T03:45:42.275422+00:00
-- url     : https://prove2.me/submissions/cb6696af-edbd-4a99-8721-d27ec613e514

import Mathlib
import Theorems.hex_f0.hex_44.Thm_TaoFivePrimes_rosser_schoenfeld_totient_pointwise
import Theorems.hex_95.hex_63.Thm_TaoFivePrimes_theta_cert_totient_gamma_lower
open Real Finset

theorem solution {q : ℕ} (hq : 1 ≤ q) {r : ℝ} (hr : 3 ≤ r) (hqr : (q : ℝ) ≤ r) :
    (q : ℝ) / Nat.totient q < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log r) +
      2.50637 / Real.log (Real.log r) := by
  let a : ℝ := Real.exp Real.eulerMascheroniConstant
  let c : ℝ := 2.50637
  let u : ℝ := Real.log (Real.log r)
  have hγ : (57721565 / 10 ^ 8 : ℝ) ≤ Real.eulerMascheroniConstant :=
    TaoFivePrimes.theta_cert_totient_gamma_lower
  have hγ0 : 0 ≤ Real.eulerMascheroniConstant := by linarith
  have ha : (7 / 4 : ℝ) ≤ a := by
    have hs := Real.sum_le_exp_of_nonneg hγ0 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    dsimp [a]
    nlinarith
  have ha1 : (1 : ℝ) ≤ a := by linarith
  have hr0 : 0 < r := by linarith
  have hlogr1 : (1 : ℝ) < Real.log r := by
    exact (Real.lt_log_iff_exp_lt hr0).2 (lt_of_lt_of_le Real.exp_one_lt_three hr)
  have hu : 0 < u := by
    dsimp [u]
    exact Real.log_pos hlogr1
  have hlog30 : (17 / 5 : ℝ) < Real.log (30 : ℝ) := by
    have h2 := Real.log_two_gt_d9
    have h3 := Real.log_three_gt_d9
    have h5 := Real.log_five_gt_d9
    have hmul : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [show (30 : ℝ) = 2 * (3 * 5) by norm_num]
      rw [Real.log_mul (by positivity : (2 : ℝ) ≠ 0) (by positivity : (3 : ℝ) * 5 ≠ 0)]
      rw [Real.log_mul (by positivity : (3 : ℝ) ≠ 0) (by positivity : (5 : ℝ) ≠ 0)]
      ring
    rw [hmul]
    nlinarith
  have hexp15 : Real.exp (6 / 5 : ℝ) < (17 / 5 : ℝ) := by
    rw [show (6 / 5 : ℝ) = 1 + 1 / 5 by norm_num, Real.exp_add]
    have h15 : Real.exp (1 / 5 : ℝ) ≤ (5 / 4 : ℝ) := by
      have h := Real.one_sub_inv_le_log_of_pos (show 0 < (5 / 4 : ℝ) by norm_num)
      norm_num at h
      exact (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 5 / 4)).1 (by simpa using h)
    calc
      Real.exp 1 * Real.exp (1 / 5 : ℝ) < 2.7182818286 * (5 / 4 : ℝ) := by
        exact mul_lt_mul Real.exp_one_lt_d9 h15 (Real.exp_pos _) (by norm_num)
      _ < 17 / 5 := by norm_num
  have hloglog30 : (6 / 5 : ℝ) < Real.log (Real.log (30 : ℝ)) := by
    exact (Real.lt_log_iff_exp_lt (by linarith : (0 : ℝ) < Real.log (30 : ℝ))).2
      (lt_trans hexp15 hlog30)
  by_cases hq29 : q ≤ 29
  · have hnat : q ≤ 3 * Nat.totient q := by
      interval_cases q <;> decide
    have htotpos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
    have hle : (q : ℝ) / Nat.totient q ≤ 3 := by
      rw [div_le_iff₀ (by exact_mod_cast htotpos)]
      exact_mod_cast hnat
    have hgt : (3 : ℝ) < a * u + c / u := by
      have hquad : 0 < a * u ^ 2 + c - u * 3 := by
        have hs : 0 ≤ a * u ^ 2 - (7 / 4 : ℝ) * u ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg u)]
        dsimp [c]
        nlinarith [hs, sq_nonneg (u - 6 / 7)]
      have hmul : 0 < (a * u + c / u - 3) * u := by
        field_simp [hu.ne']
        exact hquad
      rcases (mul_pos_iff.mp hmul) with h | h
      · linarith
      · linarith
    have htarget : (3 : ℝ) < a * u + c / u := hgt
    change (q : ℝ) / Nat.totient q < a * u + c / u
    exact lt_of_le_of_lt hle htarget
  · have hq30 : 30 ≤ q := by omega
    let v : ℝ := Real.log (Real.log q)
    have hqlog30 : (17 / 5 : ℝ) < Real.log (q : ℝ) := by
      have hmono : Real.log (30 : ℝ) ≤ Real.log (q : ℝ) :=
        Real.log_le_log (by norm_num : (0 : ℝ) < 30) (by exact_mod_cast hq30)
      exact lt_of_lt_of_le hlog30 hmono
    have hv1 : (1 : ℝ) < Real.log (q : ℝ) := by linarith
    have hvpos : 0 < v := by dsimp [v]; exact Real.log_pos hv1
    have h30r : (30 : ℝ) ≤ r := by
      have h30q : (30 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq30
      exact le_trans h30q hqr
    have hule : (6 / 5 : ℝ) ≤ u := by
      have hmono1 : Real.log (30 : ℝ) ≤ Real.log r :=
        Real.log_le_log (by norm_num : (0 : ℝ) < 30) h30r
      have hmono2 : Real.log (Real.log (30 : ℝ)) ≤ u := by
        dsimp [u]
        exact Real.log_le_log (by linarith : (0 : ℝ) < Real.log (30 : ℝ)) hmono1
      exact le_trans (le_of_lt hloglog30) hmono2
    have hvge : (6 / 5 : ℝ) ≤ v := by
      have hmono := Real.log_le_log (by linarith : (0 : ℝ) < Real.log (30 : ℝ)) (by
        change Real.log (30 : ℝ) ≤ Real.log (q : ℝ)
        exact Real.log_le_log (by norm_num : (0 : ℝ) < 30) (by exact_mod_cast hq30))
      exact le_trans (le_of_lt hloglog30) hmono
    have hvu : v ≤ u := by
      change Real.log (Real.log (q : ℝ)) ≤ Real.log (Real.log r)
      apply Real.log_le_log (by linarith : (0 : ℝ) < Real.log (q : ℝ))
      exact Real.log_le_log (by positivity) hqr
    have hav : (7 / 4 : ℝ) * (6 / 5) ≤ a * v := by
      exact mul_le_mul ha hvge (by norm_num) (by linarith)
    have hauv : ((7 / 4 : ℝ) * (6 / 5)) * (6 / 5) ≤ a * v * u := by
      have := mul_le_mul hav hule (by norm_num) (by positivity)
      nlinarith
    have hcoef : c ≤ a * v * u := by
      dsimp [c]
      norm_num at hauv ⊢
      nlinarith
    have hmono_mul : (a * v + c / v) * (v * u) ≤ (a * u + c / u) * (v * u) := by
      field_simp [hu.ne', hvpos.ne']
      nlinarith [mul_nonneg (sub_nonneg.mpr hvu) (sub_nonneg.mpr hcoef)]
    have hmono : a * v + c / v ≤ a * u + c / u :=
      le_of_mul_le_mul_right hmono_mul (mul_pos hvpos hu)
    have hpt := TaoFivePrimes.rosser_schoenfeld_totient_pointwise q (by omega : 3 ≤ q)
    change (q : ℝ) / Nat.totient q < a * u + c / u
    refine lt_of_lt_of_le ?_ hmono
    simpa [a, c, v] using hpt
