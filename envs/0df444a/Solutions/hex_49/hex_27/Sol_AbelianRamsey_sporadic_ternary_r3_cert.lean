-- Prove2me | solution 1 for AbelianRamsey.sporadic_ternary_r3_cert
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:24:41.843829+00:00
-- url     : https://prove2.me/submissions/265337d6-89a8-438f-813a-cee9e6bcf080

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution :
    hasAbPowerQ 3 3 [0, 1, 1, 2, 1, 2, 1, 1, 0] = false ∧
    hasAbAntiPowerQ 3 3 [0, 1, 1, 2, 1, 2, 1, 1, 0] = false := by
  decide +kernel
