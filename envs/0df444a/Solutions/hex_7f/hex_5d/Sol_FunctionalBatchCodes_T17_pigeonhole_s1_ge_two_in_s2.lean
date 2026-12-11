-- Prove2me | solution 1 for FunctionalBatchCodes.T17_pigeonhole_s1_ge_two_in_s2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:15:54.826877+00:00
-- url     : https://prove2.me/submissions/b437ede1-eb7c-494b-bcd8-5c59a7413297

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution (q c1 c2 : Nat)
    (hsum : c1 + c2 ≤ q + 1) (hc1_bound : c2 = 0 → c1 = q + 2) :
    2 ≤ c1 + 2 * c2 := by omega
