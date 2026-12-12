-- Prove2me | solution 1 for BealCycle17.cm_27a1_second_case_characterization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:21:45.733642+00:00
-- url     : https://prove2.me/submissions/276d5cf8-df80-4797-a968-9d6a60dd0840

import Definitions.hex_b9.hex_4e.Def_BealCycle17_9C492S

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle17

theorem solution :
    check27a1Under100 = true ∧
    4 * 7 - 1 = 27 * (1 * 1) ∧
    4 * 61 - 1 = 27 * (3 * 3) ∧
    4 * 331 - 1 = 27 * (7 * 7) ∧
    4 * 547 - 1 = 27 * (9 * 9) := by
  decide
