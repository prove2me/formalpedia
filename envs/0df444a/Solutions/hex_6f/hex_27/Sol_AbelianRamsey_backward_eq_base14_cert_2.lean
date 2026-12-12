-- Prove2me | solution 2 for AbelianRamsey.backward_eq_base14_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:27:11.986303+00:00
-- url     : https://prove2.me/submissions/d1b411ff-894d-4da7-a600-e18647b31dac

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution :
    enumBackward 14 =
      [[1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
       [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]] := by
  decide
