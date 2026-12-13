-- Prove2me | solution 1 for Helfgott.rs110PsiTL_313_457_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T12:32:02.664029+00:00
-- url     : https://prove2.me/submissions/600e1af5-c2c5-4ae9-bbf7-5a751ef047a7

import Mathlib
import Theorems.hex_6c.hex_28.Thm_ExplicitPNT_dusart_table1_psi_power_error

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
      ∀ x : ℝ, Real.exp 313 ≤ x → x ≤ Real.exp 457 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by
  intro hRH x hx hx2
  have hxp : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set L : ℝ := Real.log x with hLdef
  have hL1300 : (313 : ℝ) ≤ L := by
    rw [hLdef]
    exact (Real.le_log_iff_exp_le hxp).mpr hx
  have hLpos : 0 < L := by linarith
  have hxexp : x = Real.exp L := by rw [hLdef, Real.exp_log hxp]
  have h300 : (300 : ℝ) ≤ L := by linarith
  have hdus := ExplicitPNT.dusart_table1_psi_power_error L h300
  rw [← hxexp] at hdus

  have hsqrt_eq : Real.sqrt x = Real.exp (L / 2) := by
    have h1 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hxp.le
    have h2 : (Real.exp (L / 2)) ^ 2 = x := by
      rw [sq, ← Real.exp_add]
      have heq : L / 2 + L / 2 = L := by ring
      rw [heq, hxexp]
    nlinarith [Real.sqrt_nonneg x, (Real.exp_pos (L / 2)).le]
  have hsqrt_le : Real.sqrt x ≤ Real.exp (9 * L / 10) := by
    rw [hsqrt_eq]
    exact Real.exp_le_exp.mpr (by linarith)

  have hL10 : 0 ≤ L / 10 := by linarith
  have hfac := Real.pow_div_factorial_le_exp (L / 10) hL10 8
  norm_num at hfac
  have hL7 : (313 : ℝ) ^ 7 ≤ L ^ 7 := by gcongr
  norm_num at hL7
  have hbig : 146.5 * L < 0.0077629 * ((L / 10) ^ 8 / 40320) := by
    nlinarith [hL7, hL1300]
  have hbig2 : 146.5 * L < 0.0077629 * Real.exp (L / 10) := by
    exact lt_of_lt_of_le hbig (mul_le_mul_of_nonneg_left hfac (by norm_num))

  have hpos : 0 < Real.exp (9 * L / 10) := Real.exp_pos _
  have hdecomp : Real.exp L = Real.exp (9 * L / 10) * Real.exp (L / 10) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have htarget : 146.5 * Real.exp (9 * L / 10) < 0.0077629 * x / Real.log x := by
    rw [← hLdef]
    rw [hxexp]
    rw [lt_div_iff₀ hLpos, hdecomp]
    have hm := mul_lt_mul_of_pos_left hbig2 hpos
    nlinarith [hm]

  have hsum_le : 140 * Real.exp (9 * L / 10) + 6.5 * Real.sqrt x ≤
      146.5 * Real.exp (9 * L / 10) := by
    nlinarith [hsqrt_le, hpos.le]
  have hpsi_exp : 140 * Real.exp (9 * L / 10) < 0.0077629 * x / Real.log x := by
    nlinarith [hsum_le, htarget, Real.sqrt_nonneg x]
  have hpsi : |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x :=
    lt_of_le_of_lt hdus hpsi_exp
  have hmain2 : |Chebyshev.psi x - x| + 6.5 * Real.sqrt x <
      0.0077629 * x / Real.log x := by
    nlinarith [hdus, hsum_le, htarget]

  have hexp947 : (100000 : ℝ) ≤ Real.exp 313 := by
    have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
    have hp : Real.exp 313 = Real.exp 1 ^ 313 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hp]
    have hpow12 : (100000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 12 := by norm_num
    have hmono : (2.7182818283 : ℝ) ^ 12 ≤ (2.7182818283 : ℝ) ^ 313 := by
      exact pow_le_pow_right₀ (by norm_num) (by norm_num : 12 ≤ 313)
    calc (100000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 12 := hpow12
      _ ≤ (2.7182818283 : ℝ) ^ 313 := hmono
      _ ≤ Real.exp 1 ^ 313 := pow_le_pow_left₀ (by norm_num) he1 313
  have hx5 : (100000 : ℝ) ≤ x := hexp947.trans hx
  have hterr : |Chebyshev.theta x - x| ≤ |Chebyshev.psi x - x| + 6.5 * Real.sqrt x := by
    rw [abs_le]
    constructor
    · nlinarith [neg_abs_le (Chebyshev.psi x - x), psi_sub_theta_le hx5,
        Chebyshev.theta_le_psi x]
    · nlinarith [le_abs_self (Chebyshev.psi x - x), Chebyshev.theta_le_psi x,
        Real.sqrt_nonneg x]
  exact ⟨hpsi, lt_of_le_of_lt hterr hmain2⟩
