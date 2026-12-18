-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel37_1_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:58:54.343745+00:00
-- url     : https://prove2.me/submissions/710916b2-b8fc-4495-aa7c-98cdd0596da0

import Mathlib
import Definitions.hex_9e.hex_82.Def_OAIQ098G1420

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel37_1Expr j i k = kernel37_1 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
