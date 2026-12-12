-- Prove2me | solution 1 for AbelianRamsey.backward_eq_base14_cert
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:26:42.867575+00:00
-- url     : https://prove2.me/submissions/bb43919f-d40c-4964-87ab-5b76fe17797d

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution :
    enumBackward 14 =
      [[1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
       [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]] := by
  decide +kernel
