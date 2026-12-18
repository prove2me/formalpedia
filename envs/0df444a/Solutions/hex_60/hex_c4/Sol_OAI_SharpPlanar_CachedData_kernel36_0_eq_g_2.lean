-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel36_0_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:33:50.506808+00:00
-- url     : https://prove2.me/submissions/278a456c-52f7-4052-b25b-fa1be943a3b5

import Mathlib
import Definitions.hex_c9.hex_48.Def_OAIQ098G608
import Definitions.hex_5e.hex_89.Def_OAIQ098G1417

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel36_0Expr j i k = kernel36_0 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
