-- Prove2me | solution 1 for BraidLogConcavityCore.ramp_strict_lc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:04:31.435425+00:00
-- url     : https://prove2.me/submissions/202c5ffb-d82f-4006-b421-5d44a0129f1e

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem solution (k : Int) : k * (k + 2) < (k + 1) ^ 2 := by
  have h : (k + 1) ^ 2 = (k + 1) * (k + 1) := by simp [Int.pow_succ]
  rw [h, Int.mul_add, Int.add_mul, Int.mul_add]
  omega
