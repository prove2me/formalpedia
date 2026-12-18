-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_85_0.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:58:22.644753+00:00
-- url     : https://prove2.me/submissions/e1acbcd9-fa6b-424d-bd82-18bb7ccb594f

import Mathlib
import Definitions.hex_eb.hex_ff.Def_OAIQ098G1587
import Definitions.hex_56.hex_98.Def_OAIQ098G1589

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid

namespace tm1_85_0
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end tm1_85_0

end SharpPlanar.CachedData

end OAI
end
