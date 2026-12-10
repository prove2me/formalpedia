-- Prove2me | solution 1 for YmActionUniversality.zero_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:46:27.714142+00:00
-- url     : https://prove2.me/submissions/c0468927-6527-4fff-8b17-5b497451b1be

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality
theorem solution (a : Nat) : 0 * a = 0 := by
  simp
