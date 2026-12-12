-- Prove2me | solution 1 for BealCycle17.qzeta7plus_exact_roots_and_discriminants
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:19:17.449488+00:00
-- url     : https://prove2.me/submissions/58785292-fc75-4732-b7cf-d2fa15d4c7b0

import Definitions.hex_b9.hex_4e.Def_BealCycle17_9C492S

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle17

theorem solution :
    z7EvalCubic (-1) (-2) 1 (0, -1, 0) = (0, 0, 0) ∧
    z7EvalCubic (-1) (-2) 1 (2, 0, -1) = (0, 0, 0) ∧
    z7EvalCubic (-1) (-16) 29 (4, 1, -2) = (0, 0, 0) ∧
    z7EvalCubic 0 (-7) 7 (1, -2, -1) = (0, 0, 0) ∧
    cubicDisc (-1) (-2) 1 = 7 * 7 ∧
    cubicDisc (-1) (-16) 29 = 49 * 49 ∧
    cubicDisc 0 (-7) 7 = 7 * 7 := by
  decide
