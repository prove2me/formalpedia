-- Prove2me | solution 1 for ENNReal.div_pow
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T13:16:35.606704+00:00
-- url     : https://prove2.me/submissions/78685e4d-aca0-4d77-9b10-9eb5706257d2

import Mathlib

open ENNReal

set_option autoImplicit false

theorem solution (a b : ℝ≥0∞) (n : ℕ) : (a / b) ^ n = a ^ n / b ^ n := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
