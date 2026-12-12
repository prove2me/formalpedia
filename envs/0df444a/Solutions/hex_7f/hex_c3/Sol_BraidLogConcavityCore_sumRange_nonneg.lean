-- Prove2me | solution 1 for BraidLogConcavityCore.sumRange_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:06:35.428958+00:00
-- url     : https://prove2.me/submissions/a6b3d8ed-6594-4be5-b5f4-8aba6483a786

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem solution (f : Nat → Int) :
    ∀ n : Nat, (∀ i, i < n → 0 ≤ f i) → 0 ≤ sumRange f n
  | 0, _ => Int.le_refl 0
  | n + 1, h => by
    unfold sumRange
    have ih := solution f n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hlast := h n (Nat.lt_succ_self n)
    omega
