-- Prove2me | solution 1 for FunctionalBatchCodes.T16_double_projective_simplex_s2_exact_capacity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:15:55.806648+00:00
-- url     : https://prove2.me/submissions/fad081dd-8f4a-4d86-93d1-9a89c231d79b

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution (q s1 : Nat)
    (hs1_lo : 2 ≤ s1) (hs1_hi : s1 ≤ q + 2) :
    s1 + 2 * (q + 2 - s1) ≤ 2 * (q + 1) := by omega
