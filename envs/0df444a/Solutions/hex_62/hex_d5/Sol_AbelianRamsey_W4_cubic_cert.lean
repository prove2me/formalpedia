-- Prove2me | solution 1 for AbelianRamsey.W4_cubic_cert
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:27:51.908658+00:00
-- url     : https://prove2.me/submissions/03d17cb9-8922-477b-a983-6ef86833f4fc

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution : checkWrFast 4 = true := by
  decide +kernel
