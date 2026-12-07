-- Prove2me | solution 2 for TunnellMap.Examples41.targetRosterExec_41
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:32.425241+00:00
-- url     : https://prove2.me/submissions/5c910877-157b-42f6-a709-84ee4fc2fb7b

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
theorem solution : targetRosterExec 41 = [t1, t2, t3, t4] := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
