-- Prove2me | solution 1 for YM246.int_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:40:53.066008+00:00
-- url     : https://prove2.me/submissions/0616006d-5321-49bb-91cc-6f59e6475fc6

import Definitions.hex_e6.hex_6a.Def_Core_9DATBP

open YM246

theorem solution (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  omega
