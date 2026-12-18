-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel61_0_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:08:20.770124+00:00
-- url     : https://prove2.me/submissions/eca99394-cc33-4729-b747-7419850573f1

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel61_0Expr j i k = kernel61_0 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
