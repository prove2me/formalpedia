-- Prove2me | solution 1 for CrissCrossDeletion.T17_ternary_n11_breakthrough_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:32:31.324213+00:00
-- url     : https://prove2.me/submissions/50628f02-aaad-4523-b8d5-e0b1f1f94a88

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution :
    115 * (2 * 9 * (10 * 10 * 4 + 5)) * 5 < 6 * npow 3 11 * 4 ∧
    2 * 9 * (10 * 10 * 10) * 12 > 10 * npow 3 9 := by
  refine ⟨?_, ?_⟩ <;> simp [npow]
