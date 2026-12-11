-- Prove2me | solution 1 for Conway99Terwilliger.local_profile_count_exactly_4_distinct
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:20:41.158345+00:00
-- url     : https://prove2.me/submissions/3abe0bdc-c1d0-44ad-941f-d9797643741b

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    let profs :=
      [(0, 1, 2, 0, 9), (0, 0, 2, 2, 8), (1, 0, 1, 1, 9), (2, 0, 0, 0, 10)]
    profs.all (fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2 = 12) = true := by decide
