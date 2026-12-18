-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel67_1_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:26:20.386554+00:00
-- url     : https://prove2.me/submissions/765104c7-7d30-4f50-a0fc-dc6d00d36974

import Mathlib
import Definitions.hex_fc.hex_1a.Def_OAIQ098G1438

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel67_1Expr j i k = kernel67_1 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
