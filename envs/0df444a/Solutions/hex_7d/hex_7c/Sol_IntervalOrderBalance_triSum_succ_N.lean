-- Prove2me | solution 1 for IntervalOrderBalance.triSum_succ_N
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:22:04.425312+00:00
-- url     : https://prove2.me/submissions/0315dfec-ecc6-4afb-846a-5858eb5d1309

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution (f : Nat → Nat) (N k : Nat) (hk : k ≤ N) :
    triSum f (N + 1) k = triSum f N k + rowDiagPrefix f N k := by
  induction k with
  | zero => simp [triSum, rowDiagPrefix]
  | succ k ih =>
    simp only [triSum, rowDiagPrefix]
    rw [ih (Nat.le_of_succ_le hk)]
    have heq : N + 1 - k = (N - k) + 1 := by omega
    rw [heq, partialSum, Nat.mul_add]
    omega
