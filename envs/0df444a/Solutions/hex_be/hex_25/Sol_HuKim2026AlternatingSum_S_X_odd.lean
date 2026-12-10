-- Prove2me | solution 1 for HuKim2026AlternatingSum.S_X_odd
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:05:53.256795+00:00
-- url     : https://prove2.me/submissions/d30dadb1-162e-4b8e-98f2-6390303e6a3e

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib
open HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem solution (m : ℕ) (hm : Odd m) : S m X = ((m : ℚ) - 1) / 2 := by
  obtain ⟨n, rfl⟩ := hm
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have e : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by ring
    rw [e, S, Finset.sum_range_succ, Finset.sum_range_succ, ← S, ih]
    simp only [eval_X]
    simp only [pow_succ, pow_mul, neg_one_sq, one_pow]
    push_cast; ring


