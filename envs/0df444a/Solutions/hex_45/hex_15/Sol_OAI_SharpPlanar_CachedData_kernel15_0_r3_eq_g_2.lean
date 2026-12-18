-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel15_0_r3_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:12:39.483488+00:00
-- url     : https://prove2.me/submissions/bb9e624e-a657-4a2b-b010-3e9996dd8704

import Mathlib
import Definitions.hex_d2.hex_24.Def_OAIQ098G121
import Definitions.hex_32.hex_31.Def_OAIQ098G302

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
theorem _root_.solution (i k : Fin 16) : kernel15_0Expr 3 i k = kernel15_0_r3 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
