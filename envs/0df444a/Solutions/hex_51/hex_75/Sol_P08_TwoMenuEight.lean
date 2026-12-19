-- Prove2me | solution 1 for P08_TwoMenuEight
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:49:54.545948+00:00
-- url     : https://prove2.me/submissions/9052208b-ab5c-4c97-b1f5-3867ba7f4900

import Definitions.hex_37.hex_06.Def_P08_TwoMenuEightModel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem solution : P13B.TwoMenuEight.Statement := by
  unfold P13B.TwoMenuEight.Statement
  decide

#print axioms solution
