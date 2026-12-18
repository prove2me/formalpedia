-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_15_0.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:15:18.447095+00:00
-- url     : https://prove2.me/submissions/104561fd-8e71-41d6-9398-7299f96584b8

import Mathlib
import Definitions.hex_8d.hex_ef.Def_OAIQ098G1456
import Definitions.hex_68.hex_94.Def_OAIQ098G1502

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
namespace tm0_15_0
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm0_15_0

end SharpPlanar.CachedData

end OAI
end
