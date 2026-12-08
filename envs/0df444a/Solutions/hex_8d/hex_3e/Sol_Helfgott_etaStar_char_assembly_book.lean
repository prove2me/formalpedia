-- Prove2me | solution 1 for Helfgott.etaStar_char_assembly_book
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:49:29.140175+00:00
-- url     : https://prove2.me/submissions/1b44d31b-70c6-4ae5-9156-f09961576acc

import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.NormNum

set_option autoImplicit false

theorem solution : ¬ (∀ (x : ℝ) (_hx : (49 : ℝ) * 10 ^ 25 ≤ x) (y : ℝ)
    (_hy : y = x / 49)
    (q : ℕ) (_hq : 1 ≤ q) (_hqle : (q : ℝ) ≤ 300000)
    (_hφ : (q : ℝ) ≤ 5.53 * q.totient)
    (M : ℂ) (E D : ℝ)
    (_hM : ‖M‖ ≤ (0.01125 * (5.53 : ℝ)) * y)
    (_hE : E ≤ (1.4874e-6 + 1e-17) * y)
    (_hD : D ≤ 2e-9 * y)
    (_hD0 : 0 ≤ D) (_hE0 : 0 ≤ E) (_hy0 : 0 < y),
    D + ‖M‖ / q.totient + Real.sqrt q * (E + D) ≤ 0.0121 * (x / 49)) := by
  intro h
  have hbad := h ((49 : ℝ) * 10 ^ 25) (by norm_num) (10 ^ 25) (by norm_num)
    1 (by norm_num) (by norm_num) (by norm_num)
    (((2 : ℝ) * 10 ^ 23 : ℝ) : ℂ) 0 0
    (by norm_num [Complex.norm_real, Real.norm_eq_abs])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Complex.norm_real, Real.norm_eq_abs] at hbad

