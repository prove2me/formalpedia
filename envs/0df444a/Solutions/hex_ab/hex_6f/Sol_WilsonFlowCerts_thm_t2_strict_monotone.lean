-- Prove2me | solution 1 for WilsonFlowCerts.thm_t2_strict_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T13:41:17.273009+00:00
-- url     : https://prove2.me/submissions/35a0d2d4-16ae-414e-bd02-774a1252e1c5

import Definitions.hex_a8.hex_b0.Def_WilsonFlowCerts_912SKV

open WilsonFlowCerts

theorem solution : strictlyDecreasingRatios table2 = true := rfl
