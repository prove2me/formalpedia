-- Prove2me | solution 1 for HuKim2026AlternatingSum.product_examples
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:05:58.607606+00:00
-- url     : https://prove2.me/submissions/6e5b1c09-3526-4689-9685-ab8fe41db4e7

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib
open HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem solution (a : ℚ) :
    (euler 2).eval a + (euler 4).eval a = a ^ 2 * (a - 1) ^ 2 ∧
      2 * (Polynomial.bernoulli 3).eval a = a * (a - 1) * (2 * a - 1) := by
  constructor
  · simp only [euler, avgInv, natDegree_X_pow, Finset.sum_range_succ, Finset.sum_range_zero,
      Function.iterate_succ_apply', Function.iterate_zero_apply, delta, shift, eval_add, eval_mul, eval_C,
      eval_sub, eval_comp, eval_X, eval_one, eval_pow, zero_add]
    ring
  · simp [Polynomial.bernoulli, Finset.sum_range_succ, _root_.bernoulli, bernoulli'_three, bernoulli'_two,
      Nat.choose]
    ring


