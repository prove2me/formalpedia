-- Prove2me | solution 1 for LgtRecoverabilityWilsonV2.creutz_ratio_zero_in_perimeter_law
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:57:54.455577+00:00
-- url     : https://prove2.me/submissions/b6e1ad9b-2f02-444b-a833-7a7763892403

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (c0 mu R T : Int) :
    negLogWilson c0 mu 0 R T + negLogWilson c0 mu 0 (R - 1) (T - 1)
    - negLogWilson c0 mu 0 R (T - 1) - negLogWilson c0 mu 0 (R - 1) T = 0 := by
  unfold negLogWilson
  grind
