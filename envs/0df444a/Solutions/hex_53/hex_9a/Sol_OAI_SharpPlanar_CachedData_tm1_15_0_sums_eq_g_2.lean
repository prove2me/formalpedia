-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_15_0.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:13:58.800703+00:00
-- url     : https://prove2.me/submissions/fb370025-a528-42eb-a78d-5181c2b8701f

import Mathlib
import Definitions.hex_9b.hex_1a.Def_OAIQ098G1551
import Definitions.hex_22.hex_ca.Def_OAIQ098G1553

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

namespace tm1_15_0
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm1_15_0

end SharpPlanar.CachedData

end OAI
end
