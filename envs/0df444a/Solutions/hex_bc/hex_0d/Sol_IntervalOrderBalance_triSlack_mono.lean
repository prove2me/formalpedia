-- Prove2me | solution 1 for IntervalOrderBalance.triSlack_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:23:27.477034+00:00
-- url     : https://prove2.me/submissions/b6be0769-ae07-4509-af77-038d3b5b8ae0

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution (m a0 : Nat) {r s : Nat} (h : r ≤ s) :
    triSlack m a0 r ≤ triSlack m a0 s := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [triSlack]
    omega
