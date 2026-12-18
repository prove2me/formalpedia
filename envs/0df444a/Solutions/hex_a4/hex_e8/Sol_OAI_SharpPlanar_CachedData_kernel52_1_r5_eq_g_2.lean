-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel52_1_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:57:52.385869+00:00
-- url     : https://prove2.me/submissions/af238b14-0d42-491c-9212-e3bf7ca92f8a

import Mathlib
import Definitions.hex_6c.hex_53.Def_OAIQ098G1430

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
theorem _root_.solution (i k : Fin 16) : kernel52_1Expr 5 i k = kernel52_1_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
