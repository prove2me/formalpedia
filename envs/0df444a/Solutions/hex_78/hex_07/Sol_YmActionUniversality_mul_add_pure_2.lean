-- Prove2me | solution 2 for YmActionUniversality.mul_add_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:49:29.036969+00:00
-- url     : https://prove2.me/submissions/305a521a-2811-4cff-8e81-53a0ea931262

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH
import Theorems.hex_34.hex_05.Thm_YmActionUniversality_add_mul_pure
import Theorems.hex_25.hex_5b.Thm_YmActionUniversality_mul_comm_pure

open YmActionUniversality

theorem solution (a b c : Nat) : a * (b + c) = a * b + a * c := by
  rw [mul_comm_pure a (b + c), add_mul_pure, mul_comm_pure b a, mul_comm_pure c a]
