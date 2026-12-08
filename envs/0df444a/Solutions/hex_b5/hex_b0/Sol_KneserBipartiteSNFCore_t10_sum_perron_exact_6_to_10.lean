-- Prove2me | solution 1 for KneserBipartiteSNFCore.t10_sum_perron_exact_6_to_10
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:24:13.829861+00:00
-- url     : https://prove2.me/submissions/3dd4ff43-98e0-408d-82de-b15ea3cdf86b

import Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB

open KneserBipartiteSNFCore

theorem solution :
    (3 * 36 + 30 - 16) / 2 = 61 ∧
    (3 * 49 + 35 - 16) / 2 = 83 ∧
    (3 * 64 + 40 - 16) / 2 = 108 ∧
    (3 * 81 + 45 - 16) / 2 = 136 ∧
    (3 * 100 + 50 - 16) / 2 = 167 := by decide
