-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_85_1.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:00:53.755334+00:00
-- url     : https://prove2.me/submissions/ce4c8553-3a9a-41a2-a35f-b0e64330cc16

import Mathlib
import Definitions.hex_eb.hex_ff.Def_OAIQ098G1587
import Definitions.hex_5c.hex_58.Def_OAIQ098G1588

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

namespace tm1_85_1
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm1_85_1

end SharpPlanar.CachedData

end OAI
end
