-- Prove2me | solution 1 for KneserBipartiteSNFCore.t07_perron_diff_vanishes_at_8
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:19:11.248502+00:00
-- url     : https://prove2.me/submissions/164467fe-b0b0-4c4a-baf0-fea671a9fac2

import Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB

open KneserBipartiteSNFCore

theorem solution :
    ((8 - 1) * (8 - 8) : Int) / 2 = 0 := by decide
