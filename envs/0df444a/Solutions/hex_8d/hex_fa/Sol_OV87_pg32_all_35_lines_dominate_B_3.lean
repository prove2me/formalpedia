-- Prove2me | solution 3 for OV87.pg32_all_35_lines_dominate_B
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:18:11.042691+00:00
-- url     : https://prove2.me/submissions/58aa5efb-935c-44ba-a48e-80bb415fe850

import Definitions.hex_dd.hex_68.Def_OV87

open OV87
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    projLines.all (fun x =>
      (incMask x.1 ||| incMask x.2.1 ||| incMask x.2.2) == full15) = true := by
  first | rfl | decide
