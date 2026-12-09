-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_lt_K_i_ge2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:47:43.396093+00:00
-- url     : https://prove2.me/submissions/714a26eb-8c48-4cc2-af03-8a91269d17d1

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (K p d1 di d_partner sum_other : Nat)
    (hp : 2 ≤ p) (h3p : 3 * p ≤ K - 1)
    (hord1 : di ≤ d1) (hord2 : d_partner ≤ di)
    (hd1_in : d1 ≤ sum_other)
    (htot : di + d_partner + sum_other = 2 * K - 3 * p) :
    3 ≤ sum_other := by
  omega
