-- Prove2me | solution 1 for C89cBilinearRefinement.ell2p_eq_of_inU
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:27:11.891197+00:00
-- url     : https://prove2.me/submissions/4d79d956-ac1b-4b31-b9fe-227f840c7da4

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution (a0 b0 : Bool) (rest : List (Bool × Bool)) (zm2 zm1 : Bool)
    (hU : inU ((a0, b0) :: rest) zm2 = true) :
    ell2p ((a0, b0) :: rest) zm2 zm1 = xor zm2 (ell2 ((a0, b0) :: rest) zm2 zm1) := by
  simp only [inU, allPairXor] at hU
  simp only [ell2p, ell2, xorFirsts]
  cases a0 <;> cases b0 <;> cases zm2 <;> cases zm1 <;> cases xorFirsts rest <;> simp_all
