-- Prove2me | solution 1 for DerivativeChainPrivate.retrograde_halfplane_threshold
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-28T17:15:14.200789+00:00
-- url     : https://prove2.me/submissions/0ca4ccb1-9238-448e-a492-668e26ec23fb

import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

theorem solution
    (t μ : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hcond : 2 * Real.sqrt (t * (1 - t)) < μ) :
    2 * Real.sqrt (t * (1 - t)) * Real.sqrt (1 - μ ^ 2) < (1 - 2 * t) * μ := by
  have h1m2t : 0 < 1 - 2 * t := by linarith
  have ht1m : 0 ≤ t * (1 - t) := by nlinarith
  have h1mμ2 : 0 ≤ 1 - μ ^ 2 := by nlinarith
  have hsqrt_nonneg : 0 ≤ 2 * Real.sqrt (t * (1 - t)) := by positivity
  have hsq : (2 * Real.sqrt (t * (1 - t))) ^ 2 < μ ^ 2 := by
    nlinarith
  have h4t : 4 * (t * (1 - t)) < μ ^ 2 := by
    have : (2 * Real.sqrt (t * (1 - t))) ^ 2 = 4 * (t * (1 - t)) := by
      rw [mul_pow, Real.sq_sqrt ht1m]
      norm_num
    linarith
  have hlhs_nonneg : 0 ≤ 2 * Real.sqrt (t * (1 - t)) * Real.sqrt (1 - μ ^ 2) := by positivity
  have hrhs_pos : 0 < (1 - 2 * t) * μ := by
    have hμpos : 0 < μ := lt_of_le_of_lt hsqrt_nonneg hcond
    exact mul_pos h1m2t hμpos
  have hsq_lt : (2 * Real.sqrt (t * (1 - t)) * Real.sqrt (1 - μ ^ 2)) ^ 2 <
      ((1 - 2 * t) * μ) ^ 2 := by
    have hl : (2 * Real.sqrt (t * (1 - t)) * Real.sqrt (1 - μ ^ 2)) ^ 2 =
        4 * (t * (1 - t)) * (1 - μ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ht1m, Real.sq_sqrt h1mμ2]
      ring
    rw [hl]
    have hid : ((1 - 2 * t) * μ) ^ 2 - 4 * (t * (1 - t)) * (1 - μ ^ 2) =
        μ ^ 2 - 4 * (t * (1 - t)) := by ring
    linarith
  nlinarith

