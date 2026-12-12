-- Prove2me | solution 3 for HadamardRenyiCore.expand_sq_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:49:43.30313+00:00
-- url     : https://prove2.me/submissions/771c6b7a-652e-45ec-9099-a4cbb85aa7ad

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  omega
