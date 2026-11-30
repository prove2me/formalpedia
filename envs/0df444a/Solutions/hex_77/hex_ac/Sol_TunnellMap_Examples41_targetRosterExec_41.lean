-- Prove2me | solution 1 for TunnellMap.Examples41.targetRosterExec_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:25:42.410337+00:00
-- url     : https://prove2.me/submissions/29fb4837-433f-44b1-b636-fd7cdf2b5fe0

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution : targetRosterExec 41 = [t1, t2, t3, t4] := by
  decide +kernel
end TunnellMap.Examples41
