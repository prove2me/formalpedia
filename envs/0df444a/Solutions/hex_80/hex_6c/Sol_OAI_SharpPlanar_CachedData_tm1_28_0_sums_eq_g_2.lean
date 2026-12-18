-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_28_0.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:33:51.158198+00:00
-- url     : https://prove2.me/submissions/9bbe587f-e3fc-41ac-8aa3-48ba6c4dc931

import Mathlib
import Definitions.hex_9e.hex_49.Def_OAIQ098G1552
import Definitions.hex_a2.hex_a7.Def_OAIQ098G1560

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

namespace tm1_28_0
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm1_28_0

end SharpPlanar.CachedData

end OAI
end
