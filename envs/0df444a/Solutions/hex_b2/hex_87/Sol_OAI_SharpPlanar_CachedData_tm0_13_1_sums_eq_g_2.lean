-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_13_1.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:36:06.460635+00:00
-- url     : https://prove2.me/submissions/e36b9e02-cb1e-43ec-bbb1-b9bd59e8ac7a

import Mathlib
import Definitions.hex_ff.hex_35.Def_OAIQ098G1499
import Definitions.hex_42.hex_0c.Def_OAIQ098G1501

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

namespace tm0_13_1
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm0_13_1

end SharpPlanar.CachedData

end OAI
end
