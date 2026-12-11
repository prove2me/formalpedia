-- Prove2me | solution 2 for CrissCrossDeletion.T19_binary_n27_speedup_over_85x
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:33:05.319234+00:00
-- url     : https://prove2.me/submissions/99597661-8d2c-4b4e-9ea0-5182e9f4cc1c

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution :
    (2 * 25 * (26 * 26 * 26) * 28) * 22 * 4 >
      85 * (707 * (2 * 25 * (26 * 26 + 3))) := by
  decide
