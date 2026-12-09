-- Prove2me | solution 2 for CriticalSparseQ2.int_mul4_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:31:13.495854+00:00
-- url     : https://prove2.me/submissions/a26448c2-deae-4b8e-a274-f78e2d8d42d6

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem solution (a b c d : Int) : a * b * (c * d) = a * d * (b * c) := by
  calc a * b * (c * d)
      = a * (b * (c * d)) := Int.mul_assoc a b (c * d)
    _ = a * ((b * c) * d) := by rw [← Int.mul_assoc b c d]
    _ = a * (d * (b * c)) := by rw [Int.mul_comm (b * c) d]
    _ = a * d * (b * c) := (Int.mul_assoc a d (b * c)).symm
