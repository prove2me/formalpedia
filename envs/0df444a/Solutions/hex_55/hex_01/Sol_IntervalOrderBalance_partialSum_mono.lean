-- Prove2me | solution 1 for IntervalOrderBalance.partialSum_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:22:37.520817+00:00
-- url     : https://prove2.me/submissions/a9440353-5ecc-4ef2-b205-272076159f46

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution (f : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    partialSum f a ≤ partialSum f b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [partialSum]
    omega
