-- Prove2me | solution 2 for ThooftVorticesCerts.all_24_benchmarks_passed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:42:34.086016+00:00
-- url     : https://prove2.me/submissions/c73cc038-a4e1-4f5e-ad5b-4958c8f0e7b0

import Definitions.hex_6a.hex_92.Def_ThooftVorticesCerts_9H78SM

open ThooftVorticesCerts

theorem solution :
    (checkKraftConstants &&
     (table1Rows.length + table2Rows.length + table3Rows.length == 24) &&
     checkAllList checkStripRow table1Rows &&
     checkAllList checkJensenRow table2Rows &&
     checkAllList checkExact2DRow table3Rows) = true := rfl
