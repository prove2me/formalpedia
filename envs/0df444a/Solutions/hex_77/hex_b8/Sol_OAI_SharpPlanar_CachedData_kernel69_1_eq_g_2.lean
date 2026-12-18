-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel69_1_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:28:41.938706+00:00
-- url     : https://prove2.me/submissions/e8ac78a0-fcc4-45cd-892b-a3f49ca0d463

import Mathlib
import Definitions.hex_b9.hex_72.Def_OAIQ098G1441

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel69_1Expr j i k = kernel69_1 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
