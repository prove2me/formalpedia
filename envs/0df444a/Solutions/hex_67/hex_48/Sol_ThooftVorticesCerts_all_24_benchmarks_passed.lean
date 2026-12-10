-- Prove2me | solution 1 for ThooftVorticesCerts.all_24_benchmarks_passed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:42:19.638058+00:00
-- url     : https://prove2.me/submissions/09dd4056-4bee-48d4-802c-f427a1bba8e0

import Definitions.hex_6a.hex_92.Def_ThooftVorticesCerts_9H78SM

open ThooftVorticesCerts

theorem solution :
    (checkKraftConstants &&
     (table1Rows.length + table2Rows.length + table3Rows.length == 24) &&
     checkAllList checkStripRow table1Rows &&
     checkAllList checkJensenRow table2Rows &&
     checkAllList checkExact2DRow table3Rows) = true := by decide +kernel
