-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel79_1_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:02:04.205347+00:00
-- url     : https://prove2.me/submissions/12e5774b-ad10-4722-b737-1ea7266db211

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
theorem _root_.solution (i k : Fin 16) : kernel79_1Expr 5 i k = kernel79_1_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
