-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel85_0_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:35:24.280882+00:00
-- url     : https://prove2.me/submissions/3df98af6-b727-427f-a269-0bae23f2c105

import Mathlib
import Definitions.hex_94.hex_d0.Def_OAIQ098G1448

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
theorem _root_.solution (i k : Fin 16) : kernel85_0Expr 5 i k = kernel85_0_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
