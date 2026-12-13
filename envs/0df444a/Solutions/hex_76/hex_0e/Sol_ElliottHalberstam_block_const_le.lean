-- Prove2me | solution 1 for ElliottHalberstam.block_const_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:11:15.931028+00:00
-- url     : https://prove2.me/submissions/e08a4c67-247e-40e0-9571-7b1304aed729

import Mathlib
import Definitions.hex_a1.hex_f0.Def_EH_TypeIIEstimate

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
theorem solution {m n x q u v : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m * n ≤ x)
    (hmv : m * v ≤ x) (hnu : n * u ≤ x) (hu : 0 < u) (hv : 0 < v) (hq : 0 ≤ q) :
    √(8 * m + 5 * q ^ 2 + 8) * √(4 * n + 5 * q ^ 2 + 8) * (√m * √n) ≤
      14 * x + 9 * q * x / √v + 8 * q * x / √u + 5 * q ^ 2 * √x := by
  have hx : 0 < x := lt_of_lt_of_le (by nlinarith) hmn
  set s := √x with hs
  set a := √v with ha
  set b := √u with hb
  have hs0 : 0 < s := Real.sqrt_pos.2 hx
  have ha0 : 0 < a := Real.sqrt_pos.2 hv
  have hb0 : 0 < b := Real.sqrt_pos.2 hu
  have hs2 : s ^ 2 = x := Real.sq_sqrt hx.le
  have ha2 : a ^ 2 = v := Real.sq_sqrt hv.le
  have hb2 : b ^ 2 = u := Real.sq_sqrt hu.le
  set S := 14 * s + 9 * q * s / a + 8 * q * s / b + 5 * q ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  -- `m ≤ x / v` and `n ≤ x / u`
  have hmle : m ≤ (s / a) ^ 2 := by
    rw [div_pow, hs2, ha2, le_div_iff₀ hv]; exact hmv
  have hnle : n ≤ (s / b) ^ 2 := by
    rw [div_pow, hs2, hb2, le_div_iff₀ hu]; exact hnu
  have hAB : (8 * m + 5 * q ^ 2 + 8) * (4 * n + 5 * q ^ 2 + 8) ≤ S ^ 2 := by
    have h1 : (8 * m + 5 * q ^ 2 + 8) * (4 * n + 5 * q ^ 2 + 8) ≤
        (16 * m + 5 * q ^ 2) * (12 * n + 5 * q ^ 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 : (16 * m + 5 * q ^ 2) * (12 * n + 5 * q ^ 2) ≤
        192 * s ^ 2 + 80 * q ^ 2 * (s / a) ^ 2 + 60 * q ^ 2 * (s / b) ^ 2 + 25 * q ^ 4 := by
      have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
      nlinarith [mul_le_mul_of_nonneg_left hmle hq2, mul_le_mul_of_nonneg_left hnle hq2]
    have h3 : 192 * s ^ 2 + 80 * q ^ 2 * (s / a) ^ 2 + 60 * q ^ 2 * (s / b) ^ 2 + 25 * q ^ 4 ≤
        S ^ 2 := by
      have e1 : 9 * q * s / a = 9 * q * (s / a) := by ring
      have e2 : 8 * q * s / b = 8 * q * (s / b) := by ring
      rw [hS, e1, e2]
      have p1 : 0 ≤ s / a := by positivity
      have p2 : 0 ≤ s / b := by positivity
      nlinarith [mul_nonneg hs0.le (mul_nonneg hq p1), mul_nonneg hs0.le (mul_nonneg hq p2),
        mul_nonneg hs0.le (sq_nonneg q), mul_nonneg (mul_nonneg hq p1) (mul_nonneg hq p2),
        mul_nonneg (mul_nonneg hq p1) (sq_nonneg q), mul_nonneg (mul_nonneg hq p2) (sq_nonneg q),
        sq_nonneg s, sq_nonneg (q * (s / a)), sq_nonneg (q * (s / b))]
    exact h1.trans (h2.trans h3)
  have hsqrtAB : √(8 * m + 5 * q ^ 2 + 8) * √(4 * n + 5 * q ^ 2 + 8) ≤ S := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_iff.2 ⟨hS0, hAB⟩
  have hsqrtmn : √m * √n ≤ s := by
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt hmn
  calc √(8 * m + 5 * q ^ 2 + 8) * √(4 * n + 5 * q ^ 2 + 8) * (√m * √n)
      ≤ S * s := mul_le_mul hsqrtAB hsqrtmn (by positivity) hS0
    _ = 14 * x + 9 * q * x / a + 8 * q * x / b + 5 * q ^ 2 * s := by
        rw [hS, ← hs2]; ring
