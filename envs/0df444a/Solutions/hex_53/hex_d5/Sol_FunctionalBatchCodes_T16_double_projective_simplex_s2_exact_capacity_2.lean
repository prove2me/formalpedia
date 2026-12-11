-- Prove2me | solution 2 for FunctionalBatchCodes.T16_double_projective_simplex_s2_exact_capacity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:18:30.18386+00:00
-- url     : https://prove2.me/submissions/2775885d-ad6b-4037-9321-f6e9221aeeb2

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution (q s1 : Nat)
    (hs1_lo : 2 ≤ s1) (hs1_hi : s1 ≤ q + 2) :
    s1 + 2 * (q + 2 - s1) ≤ 2 * (q + 1) := by
  omega
