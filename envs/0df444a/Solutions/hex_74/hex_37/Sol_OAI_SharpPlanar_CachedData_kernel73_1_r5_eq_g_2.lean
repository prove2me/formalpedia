-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel73_1_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:01:40.136635+00:00
-- url     : https://prove2.me/submissions/e0c40536-9f73-4258-bd42-82f6217176be

import Mathlib
import Definitions.hex_0f.hex_c7.Def_OAIQ098G1442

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
theorem _root_.solution (i k : Fin 16) : kernel73_1Expr 5 i k = kernel73_1_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
