-- Prove2me | solution 1 for CoronaSNFCore.signless_clique_corona_tl_reduce
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:06:28.996663+00:00
-- url     : https://prove2.me/submissions/b4f835db-6a79-4ce4-91d6-a4cf12f1f7aa

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem solution (q k : Int) :
    (1 - k * (q + k)) + (k - 1) * (q + k + 1) = -q := by
  rw [Int.mul_add, Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_add, Int.mul_one]
  omega
