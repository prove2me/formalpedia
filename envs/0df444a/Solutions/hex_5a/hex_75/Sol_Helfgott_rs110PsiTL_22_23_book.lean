-- Prove2me | solution 1 for Helfgott.rs110PsiTL_22_23_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T12:29:19.788846+00:00
-- url     : https://prove2.me/submissions/4af893f0-1bbd-4035-9f50-76acf115090d

import Mathlib
import Theorems.hex_47.hex_6c.Thm_Helfgott_psi_cert_gap

open scoped ArithmeticFunction.vonMangoldt

set_option maxHeartbeats 0

namespace RS110Ge1300Proof

theorem log_four_add_four_lt : Real.log 4 + 4 < (5.4 : ℝ) := by
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    have h := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)
    norm_num at h
    linarith
  rw [hlog]
  linarith [Real.log_two_lt_d9]

theorem cube_root_le {x : ℝ} (hx : 100000 ≤ x) : x ^ ((3 : ℝ)⁻¹) ≤ 0.15 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have h6 : (20 / 3 : ℝ) ≤ x ^ ((6 : ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num : (0 : ℝ) ≤ 20 / 3) hx0.le
      (by norm_num : (0 : ℝ) < 6)).2
    calc
      (20 / 3 : ℝ) ^ (6 : ℝ) ≤ 100000 := by norm_num [Real.rpow_natCast]
      _ ≤ x := hx
  have h := mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hx0.le ((3 : ℝ)⁻¹))
  rw [← Real.rpow_add hx0] at h
  rw [show (6 : ℝ)⁻¹ + (3 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow] at h
  nlinarith

theorem fifth_root_le {x : ℝ} (hx : 100000 ≤ x) : x ^ ((5 : ℝ)⁻¹) ≤ 0.04 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hbase : (25 : ℝ) ^ (10 : ℕ) ≤ x ^ (3 : ℕ) := by
    calc
      (25 : ℝ) ^ (10 : ℕ) ≤ (100000 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ x ^ (3 : ℕ) := by gcongr
  have h10 : (25 : ℝ) ≤ x ^ (3 / 10 : ℝ) := by
    apply (Real.rpow_le_rpow_iff (by norm_num) (Real.rpow_nonneg hx0.le (3 / 10 : ℝ))
      (by norm_num : (0 : ℝ) < 10)).mp
    rw [← Real.rpow_mul hx0.le]
    rw [show (3 / 10 : ℝ) * 10 = 3 by norm_num]
    simpa only [Real.rpow_ofNat] using hbase
  have h := mul_le_mul_of_nonneg_right h10 (Real.rpow_nonneg hx0.le ((5 : ℝ)⁻¹))
  rw [← Real.rpow_add hx0] at h
  rw [show (3 / 10 : ℝ) + (5 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow] at h
  nlinarith

theorem psi_sub_theta_le {x : ℝ} (hx : 100000 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 6.5 * Real.sqrt x := by
  have hx0 : 0 ≤ x := by linarith
  have h2 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg hx0 ((2 : ℝ)⁻¹))
  have h3 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg hx0 ((3 : ℝ)⁻¹))
  have h5 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg hx0 ((5 : ℝ)⁻¹))
  have h2' : Chebyshev.psi (x ^ ((2 : ℝ)⁻¹)) ≤ 5.4 * Real.sqrt x := by
    calc
      _ ≤ (Real.log 4 + 4) * x ^ ((2 : ℝ)⁻¹) := h2
      _ ≤ 5.4 * x ^ ((2 : ℝ)⁻¹) := mul_le_mul_of_nonneg_right log_four_add_four_lt.le (by positivity)
      _ = 5.4 * Real.sqrt x := by rw [Real.sqrt_eq_rpow]; norm_num
  have h3' : Chebyshev.psi (x ^ ((3 : ℝ)⁻¹)) ≤ 5.4 * (0.15 * Real.sqrt x) := by
    calc
      _ ≤ (Real.log 4 + 4) * x ^ ((3 : ℝ)⁻¹) := h3
      _ ≤ 5.4 * x ^ ((3 : ℝ)⁻¹) := mul_le_mul_of_nonneg_right log_four_add_four_lt.le (by positivity)
      _ ≤ 5.4 * (0.15 * Real.sqrt x) := mul_le_mul_of_nonneg_left (cube_root_le hx) (by norm_num)
  have h5' : Chebyshev.psi (x ^ ((5 : ℝ)⁻¹)) ≤ 5.4 * (0.04 * Real.sqrt x) := by
    calc
      _ ≤ (Real.log 4 + 4) * x ^ ((5 : ℝ)⁻¹) := h5
      _ ≤ 5.4 * x ^ ((5 : ℝ)⁻¹) := mul_le_mul_of_nonneg_right log_four_add_four_lt.le (by positivity)
      _ ≤ 5.4 * (0.04 * Real.sqrt x) := mul_le_mul_of_nonneg_left (fifth_root_le hx) (by norm_num)
  have h := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  nlinarith [Real.sqrt_nonneg x]

end RS110Ge1300Proof

open RS110Ge1300Proof

theorem solution :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 22 ≤ x → x ≤ Real.exp 23 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by
  intro hRH x hx hx'
  have hxp : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlog_pos : 0 < Real.log x := by
    have h := (Real.le_log_iff_exp_le hxp).mpr hx
    linarith
  have hlog_le : Real.log x ≤ 23 := (Real.log_le_iff_le_exp hxp).mpr hx'
  have hexp1_ge : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
  have hexp22_pow : Real.exp 22 = Real.exp 1 ^ 22 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp22_ge_3580 : (3580000000 : ℝ) ≤ Real.exp 22 := by
    rw [hexp22_pow]
    calc (3580000000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 22 := by norm_num
      _ ≤ Real.exp 1 ^ 22 := pow_le_pow_left₀ (by norm_num) hexp1_ge 22
  have hexp22_ge : (1500 : ℝ) ≤ Real.exp 22 := by linarith
  have hexp23_le : Real.exp 23 ≤ (10 : ℝ) ^ 10 := by
    have he : Real.exp 23 = Real.exp 1 ^ 23 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    calc Real.exp 1 ^ 23 ≤ (2.7182818286 : ℝ) ^ 23 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le (le_of_lt Real.exp_one_lt_d9) 23
      _ ≤ 10 ^ 10 := by norm_num
  have hx_lo : (1500 : ℝ) ≤ x := hexp22_ge.trans hx
  have hx_hi : x ≤ (10 : ℝ) ^ 10 := hx'.trans hexp23_le
  have hpsi_cert := Helfgott.psi_cert_gap x hx_lo hx_hi

  have hsqrt_ge : (59800 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hxp.le]
    have hsq : (59800 : ℝ) ^ 2 ≤ Real.exp 22 := by
      norm_num
      linarith [hexp22_ge_3580]
    nlinarith [hsq, hx]
  have hsqrt_pos : 0 < Real.sqrt x := by linarith

  have hnum : (7.3 : ℝ) * Real.log x < 0.0077629 * Real.sqrt x := by
    have h1 : Real.log x ≤ 23 := hlog_le
    have h2 : (59800 : ℝ) ≤ Real.sqrt x := hsqrt_ge
    nlinarith
  have htarget : (4/5 : ℝ) * Real.sqrt x + 6.5 * Real.sqrt x <
      0.0077629 * x / Real.log x := by
    rw [lt_div_iff₀ hlog_pos]
    have hsqrt_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxp.le
    nlinarith [hnum, hsqrt_sq]

  have hpsi : |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x := by
    have htmp : (4/5 : ℝ) * Real.sqrt x < 0.0077629 * x / Real.log x := by
      nlinarith [htarget, hsqrt_pos]
    exact lt_of_le_of_lt hpsi_cert htmp
  have hmain2 : |Chebyshev.psi x - x| + 6.5 * Real.sqrt x <
      0.0077629 * x / Real.log x := by
    nlinarith [hpsi_cert, htarget]

  have hx5 : (100000 : ℝ) ≤ x := by
    have hsq : (100000 : ℝ) ≤ Real.exp 22 := by linarith [hexp22_ge_3580]
    exact hsq.trans hx
  have hterr : |Chebyshev.theta x - x| ≤ |Chebyshev.psi x - x| + 6.5 * Real.sqrt x := by
    rw [abs_le]
    constructor
    · nlinarith [neg_abs_le (Chebyshev.psi x - x), psi_sub_theta_le hx5,
        Chebyshev.theta_le_psi x]
    · nlinarith [le_abs_self (Chebyshev.psi x - x), Chebyshev.theta_le_psi x,
        Real.sqrt_nonneg x]
  exact ⟨hpsi, lt_of_le_of_lt hterr hmain2⟩
