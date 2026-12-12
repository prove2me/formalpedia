-- Prove2me | solution 2 for AbelianRamsey.sporadic_ternary_r3_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:27:00.507509+00:00
-- url     : https://prove2.me/submissions/74ab745d-4393-4099-aeb1-92170f8c3140

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution :
    hasAbPowerQ 3 3 [0, 1, 1, 2, 1, 2, 1, 1, 0] = false ∧
    hasAbAntiPowerQ 3 3 [0, 1, 1, 2, 1, 2, 1, 1, 0] = false := by
  decide
