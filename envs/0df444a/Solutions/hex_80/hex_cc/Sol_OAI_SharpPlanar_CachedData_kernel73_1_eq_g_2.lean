-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel73_1_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:09:47.812655+00:00
-- url     : https://prove2.me/submissions/f75a8554-8b1a-49dc-8baa-8acafb821a45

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel73_1Expr j i k = kernel73_1 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
