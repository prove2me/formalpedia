-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_43_0.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:00:15.556582+00:00
-- url     : https://prove2.me/submissions/142e8b36-e564-4a36-9295-a1d0e444b76e

import Mathlib
import Definitions.hex_9e.hex_49.Def_OAIQ098G1552
import Definitions.hex_6a.hex_10.Def_OAIQ098G1567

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

namespace tm1_43_0
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm1_43_0

end SharpPlanar.CachedData

end OAI
end
