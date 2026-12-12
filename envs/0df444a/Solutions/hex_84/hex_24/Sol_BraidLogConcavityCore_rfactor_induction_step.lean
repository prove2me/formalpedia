-- Prove2me | solution 1 for BraidLogConcavityCore.rfactor_induction_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:10:09.002257+00:00
-- url     : https://prove2.me/submissions/4d8fcf70-9362-4fb8-b7e2-8341be833c8c

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem solution (j r : Int) (w_bot w_top sum_mid : Int)
    (hw_bot : 0 ≤ w_bot)
    (hstep : (j + 1) * w_top ≤ (j + r) * w_bot + r * sum_mid) :
    (j + 1) * (sum_mid + w_top) ≤ (j + r + 1) * (w_bot + sum_mid) := by
  simp only [Int.mul_add, Int.add_mul, Int.one_mul] at hstep ⊢
  omega
