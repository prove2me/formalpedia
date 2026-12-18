-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel79_1_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:13:07.426967+00:00
-- url     : https://prove2.me/submissions/acd00e98-03c5-4b15-ad16-3b92634d8c92

import Mathlib
import Definitions.hex_b8.hex_7c.Def_OAIQ098G1445

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel79_1Expr j i k = kernel79_1 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
