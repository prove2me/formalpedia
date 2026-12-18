-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel48_0_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:55:16.481588+00:00
-- url     : https://prove2.me/submissions/3d8367e1-0ab8-48e1-b456-439a2edebd44

import Mathlib
import Definitions.hex_50.hex_95.Def_OAIQ098G1424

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
theorem _root_.solution (i k : Fin 16) : kernel48_0Expr 5 i k = kernel48_0_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
