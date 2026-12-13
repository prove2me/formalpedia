-- Prove2me | solution 1 for ElliottHalberstam.le_of_three_four_one
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:12:48.733385+00:00
-- url     : https://prove2.me/submissions/1cd03e49-a665-43f5-b17d-f8934551db4c

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution {P L R a b T x κ c : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (h : 1 ≤ P ^ 3 * L ^ 4 * R) (hx : 0 < x) (hT : 1 ≤ T) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hPa : P ≤ a * T / x) (hRb : R ≤ b * T / κ)
    (hc : c = 1 / (a * b)) :
    c * x ^ (3 / 4 : ℝ) * κ / T ≤ L := by
  have hT0 : 0 < T := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by rw [hc]; positivity
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hL ?_
  have hx34 : (x ^ (3 / 4 : ℝ)) ^ 4 = x ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hP3 : P ^ 3 ≤ (a * T / x) ^ 3 := pow_le_pow_left₀ hP hPa 3
  have hbound : 1 ≤ (a * T / x) ^ 3 * L ^ 4 * (b * T / κ) := by
    have hL4 : 0 ≤ L ^ 4 := by positivity
    calc 1 ≤ P ^ 3 * L ^ 4 * R := h
      _ ≤ (a * T / x) ^ 3 * L ^ 4 * (b * T / κ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hP3 hL4) hRb hR (by positivity)
  have hrew : (a * T / x) ^ 3 * L ^ 4 * (b * T / κ) = L ^ 4 * (a ^ 3 * b * T ^ 4 / (x ^ 3 * κ)) := by
    field_simp
  rw [hrew] at hbound
  have hpos : 0 < a ^ 3 * b * T ^ 4 / (x ^ 3 * κ) := by positivity
  have hL4 : x ^ 3 * κ / (a ^ 3 * b * T ^ 4) ≤ L ^ 4 := by
    rw [div_le_iff₀ (by positivity)]
    have := hbound
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at this
    linarith
  refine le_trans ?_ hL4
  rw [div_pow, mul_pow, mul_pow, hx34, hc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hκ4 : κ ^ 4 ≤ κ := by
    calc κ ^ 4 = κ * κ ^ 3 := by ring
      _ ≤ κ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hκ.le hκ1) hκ.le
      _ = κ := mul_one κ
  have hab : a ^ 3 * b ≤ (a * b) ^ 4 := by
    have h1 : a ^ 3 ≤ a ^ 4 := pow_le_pow_right₀ ha (by norm_num)
    have h2 : b ≤ b ^ 4 := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ 4 := pow_le_pow_right₀ hb (by norm_num)
    rw [mul_pow]
    exact mul_le_mul h1 h2 hb0.le (by positivity)
  have hx3 : 0 < x ^ 3 := by positivity
  have hT4 : 0 < T ^ 4 := by positivity
  rw [one_div, inv_pow]
  have key : (a * b) ^ 4 * (x ^ 3 * κ) - (a ^ 3 * b) * (x ^ 3 * κ ^ 4) ≥ 0 := by
    have : (a ^ 3 * b) * (x ^ 3 * κ ^ 4) ≤ (a * b) ^ 4 * (x ^ 3 * κ) :=
      mul_le_mul hab (mul_le_mul_of_nonneg_left hκ4 hx3.le) (by positivity) (by positivity)
    linarith
  have hab0 : 0 < (a * b) ^ 4 := by positivity
  calc ((a * b) ^ 4)⁻¹ * x ^ 3 * κ ^ 4 * (a ^ 3 * b * T ^ 4)
      = ((a * b) ^ 4)⁻¹ * ((a ^ 3 * b) * (x ^ 3 * κ ^ 4)) * T ^ 4 := by ring
    _ ≤ ((a * b) ^ 4)⁻¹ * ((a * b) ^ 4 * (x ^ 3 * κ)) * T ^ 4 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hT4.le
        linarith
    _ = x ^ 3 * κ * T ^ 4 := by field_simp
