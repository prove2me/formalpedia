-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel15_0_r2_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:15:18.611563+00:00
-- url     : https://prove2.me/submissions/2993d5c6-927d-49cf-a84e-f7ac34d31abe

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
theorem _root_.solution (i k : Fin 16) : kernel15_0Expr 2 i k = kernel15_0_r2 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
