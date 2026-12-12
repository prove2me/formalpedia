-- Prove2me | solution 1 for BraidLogConcavityCore.diff_bound_of_pick
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:05:28.328466+00:00
-- url     : https://prove2.me/submissions/e8bcca03-f69a-44e2-907f-97fc4afa98a6

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem solution (k sum_b sum_a_prev a_k : Int)
    (hk : 0 ≤ k) (hmon : sum_a_prev ≤ sum_b) (hpick : k * a_k ≤ 2 * sum_b) :
    k * (sum_a_prev + a_k) ≤ (k + 2) * sum_b := by
  rw [Int.mul_add, Int.add_mul]
  have h1 : k * sum_a_prev ≤ k * sum_b := Int.mul_le_mul_of_nonneg_left hmon hk
  omega
