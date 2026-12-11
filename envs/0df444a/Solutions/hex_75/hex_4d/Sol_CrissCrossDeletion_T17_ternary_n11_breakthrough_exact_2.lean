-- Prove2me | solution 2 for CrissCrossDeletion.T17_ternary_n11_breakthrough_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:32:37.454628+00:00
-- url     : https://prove2.me/submissions/0d02dfdf-4b1d-482e-a300-7a7b8c40f1c2

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution :
    115 * (2 * 9 * (10 * 10 * 4 + 5)) * 5 < 6 * npow 3 11 * 4 ∧
    2 * 9 * (10 * 10 * 10) * 12 > 10 * npow 3 9 := by
  decide
