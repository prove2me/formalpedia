-- Prove2me | solution 1 for Auto.le_mul_two_pow_sub
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:39:58.121135+00:00
-- url     : https://prove2.me/submissions/abf22130-9ba3-4507-b23e-7b4da38d813e

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(k d : ℕ) (hk : 1 ≤ k) :
    k + d ≤ k * 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    have h : k * (2 ^ d * 2) = 2 * (k * 2 ^ d) := by ring
    rw [h]
    generalize k * 2 ^ d = P at ih ⊢
    omega
