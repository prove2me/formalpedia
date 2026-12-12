-- Prove2me | solution 1 for CliffordSchurWeyl.mul_sub_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:29:57.037531+00:00
-- url     : https://prove2.me/submissions/86c488d0-2e78-43e9-b8ed-089dc744c0e4

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem solution (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hcomm : b * a = a * b := Int.mul_comm b a
  rw [hcomm]
  omega
