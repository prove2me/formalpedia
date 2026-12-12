-- Prove2me | solution 1 for SandpileSharpHessianExt.two_mul_tri
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:20:51.209832+00:00
-- url     : https://prove2.me/submissions/0397598c-f8f1-4013-bc16-b271fef9fc76

import Mathlib
import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution (k : Nat) : 2 * tri k = k * (k + 1) := by
  induction k with
  | zero => simp [tri]
  | succ k ih => simp only [tri]; push_cast at *; nlinarith [ih]
