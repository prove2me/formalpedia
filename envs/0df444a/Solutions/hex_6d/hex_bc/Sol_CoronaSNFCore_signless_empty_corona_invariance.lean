-- Prove2me | solution 1 for CoronaSNFCore.signless_empty_corona_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:06:12.178967+00:00
-- url     : https://prove2.me/submissions/f8ffb190-7c69-485a-a09b-cafbe8891584

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem solution (q k : Int) :
    k - (1 + k * 0) * (q + k) = -q := by
  rw [Int.mul_zero, Int.add_zero, Int.one_mul]
  omega
