-- Prove2me | solution 1 for FunctionalBatchCodes.T04_projective_simplex_capacity_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:15:16.022173+00:00
-- url     : https://prove2.me/submissions/d48072ad-51c2-4684-83e4-8479f0ed9800

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P
import Theorems.hex_1d.hex_ee.Thm_FunctionalBatchCodes_T01_single_line_counting_bound

open FunctionalBatchCodes

theorem solution (N t s1 s2 : Nat) (hN : 1 ≤ N)
    (ht : t = s1 + s2) (hs1 : s1 ≤ 1) (hs2 : 2 * s2 ≤ N - 1) :
    2 * t ≤ N + 1 :=
  T01_single_line_counting_bound N 1 t s1 s2 ht hs1 hs2 hN
