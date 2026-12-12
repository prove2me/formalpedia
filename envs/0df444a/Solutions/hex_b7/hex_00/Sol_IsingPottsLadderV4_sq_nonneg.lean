-- Prove2me | solution 1 for IsingPottsLadderV4.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:40:54.692062+00:00
-- url     : https://prove2.me/submissions/7eea329e-6693-43a3-bb9b-516c2ad1f185

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h1 : 0 ≤ -x := by omega
    have h2 := Int.mul_nonneg h1 h1
    have h3 : (-x) * (-x) = x * x := by grind
    omega
