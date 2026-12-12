-- Prove2me | solution 1 for OV98.int_pow_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:55:22.373518+00:00
-- url     : https://prove2.me/submissions/5687c479-1987-46c1-91c7-5bbdcfdbb747

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem solution (n : Int) (k : Nat) : n ^ (k + 1) = n * n ^ k := by
  rw [Int.pow_succ, Int.mul_comm]
