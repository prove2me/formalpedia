-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel60_0_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:59:25.243193+00:00
-- url     : https://prove2.me/submissions/438eef8b-bc02-4eab-9dcd-44d6a30cca3a

import Mathlib
import Definitions.hex_4b.hex_4e.Def_OAIQ098G1434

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
theorem _root_.solution (i k : Fin 16) : kernel60_0Expr 5 i k = kernel60_0_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
