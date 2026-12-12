-- Prove2me | solution 2 for SandpileSharpHessianExt.two_mul_tri
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:16:43.302373+00:00
-- url     : https://prove2.me/submissions/92d97f47-3c01-41ef-9bd8-cd165f689daf

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution (k : Nat) : 2 * tri k = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp only [tri, Nat.mul_add]
    rw [ih, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
