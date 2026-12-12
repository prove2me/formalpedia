-- Prove2me | solution 2 for AbelianRamsey.W4_cubic_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:29:08.944598+00:00
-- url     : https://prove2.me/submissions/2f208d53-b959-4f22-8463-47e3eac1675a

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution : checkWrFast 4 = true := by
  decide
