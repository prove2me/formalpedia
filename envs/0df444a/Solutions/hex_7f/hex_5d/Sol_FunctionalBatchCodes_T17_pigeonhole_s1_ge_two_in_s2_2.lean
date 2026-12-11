-- Prove2me | solution 2 for FunctionalBatchCodes.T17_pigeonhole_s1_ge_two_in_s2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:18:52.2144+00:00
-- url     : https://prove2.me/submissions/b60aaf9f-6717-4434-aea4-942c1cff1916

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution (q c1 c2 : Nat)
    (hsum : c1 + c2 ≤ q + 1) (hc1_bound : c2 = 0 → c1 = q + 2) :
    2 ≤ c1 + 2 * c2 := by
  cases Nat.decEq c2 0 with
  | isTrue h0 =>
    have hc1 := hc1_bound h0
    omega
  | isFalse hne => omega
