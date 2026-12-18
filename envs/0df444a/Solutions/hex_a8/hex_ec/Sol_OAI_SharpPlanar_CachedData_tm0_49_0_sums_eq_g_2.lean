-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_49_0.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:27:40.989222+00:00
-- url     : https://prove2.me/submissions/1e6953ce-1464-489c-8067-45f942ace501

import Mathlib
import Definitions.hex_1a.hex_e0.Def_OAIQ098G1513
import Definitions.hex_07.hex_34.Def_OAIQ098G1523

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
namespace tm0_49_0
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm0_49_0

end SharpPlanar.CachedData

end OAI
end
