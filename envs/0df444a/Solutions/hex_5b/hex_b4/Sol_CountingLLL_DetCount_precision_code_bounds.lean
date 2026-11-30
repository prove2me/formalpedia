-- Prove2me | solution 1 for CountingLLL.DetCount.precision_code_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:56:18.675873+00:00
-- url     : https://prove2.me/submissions/63a1baf5-908a-4531-851b-088b2ab76171

import Definitions.hex_c6.hex_d7.Def_CountingLLL_DetCount_Machine

set_option autoImplicit false

open CountingLLL.DetCount

theorem solution (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    ε / 2 < ((1 : ℝ) / 2) ^ precisionCode ε ∧ ((1 : ℝ) / 2) ^ precisionCode ε ≤ ε := by
  set x := Real.logb 2 (1 / ε) with hxdef
  have hε : 1 < 1 / ε := by rw [lt_div_iff₀ h0]; linarith
  have hx : 0 < x := Real.logb_pos (by norm_num) hε
  have hc1 : 1 ≤ ⌈x⌉₊ := Nat.lt_ceil.2 (by simpa using hx)
  have hs : precisionCode ε = ⌈x⌉₊ := by
    unfold precisionCode; rw [← hxdef]; exact max_eq_right hc1
  have hpos : 0 < 1 / ε := by positivity
  have h2x : (2 : ℝ) ^ x = 1 / ε := Real.rpow_logb (by norm_num) (by norm_num) hpos
  have hup : (2 : ℝ) ^ ((⌈x⌉₊ : ℕ) : ℝ) < 2 ^ (x + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Nat.ceil_lt_add_one hx.le)
  have hlo : (2 : ℝ) ^ x ≤ 2 ^ ((⌈x⌉₊ : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil x)
  rw [Real.rpow_natCast] at hup hlo
  rw [Real.rpow_add (by norm_num), Real.rpow_one, h2x] at hup
  rw [h2x] at hlo
  rw [hs, div_pow, one_pow]
  have h3 : (0 : ℝ) < 2 ^ ⌈x⌉₊ := by positivity
  constructor
  · rw [lt_div_iff₀ h3]
    have : 1 / ε * 2 * ε = 2 := by field_simp
    nlinarith
  · rw [div_le_iff₀ h3]
    have : 1 / ε * ε = 1 := by field_simp
    nlinarith
