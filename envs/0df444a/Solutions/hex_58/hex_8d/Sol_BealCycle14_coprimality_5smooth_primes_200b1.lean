-- Prove2me | solution 1 for BealCycle14.coprimality_5smooth_primes_200b1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:47:54.040926+00:00
-- url     : https://prove2.me/submissions/987d5d89-77a9-4df1-9183-8f1a43aa815d

import Definitions.hex_fb.hex_26.Def_BealCycle14_94SV37

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle14

theorem solution :
    ([3, 7, 11, 13, 17, 19, 31, 59, 71, 79] : List Nat).all is5SmoothMultKill = true := by
  decide
