-- Prove2me | solution 1 for CrissCrossDeletion.T19_binary_n27_speedup_over_85x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:32:29.377011+00:00
-- url     : https://prove2.me/submissions/c0d75547-e31b-438d-87c8-7070cd7caa12

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution :
    (2 * 25 * (26 * 26 * 26) * 28) * 22 * 4 >
      85 * (707 * (2 * 25 * (26 * 26 + 3))) := by
  decide
