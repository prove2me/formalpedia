-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.transStep_r4_10_eq_e
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:58:49.555215+00:00
-- url     : https://prove2.me/submissions/d51fa329-9c18-4d20-be0c-93aab9d1ca0a

import Mathlib
import Definitions.hex_c6.hex_d4.Def_OAIQ098E031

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
theorem _root_.solution : ∀ k : Fin 16, transStepExpr 4 10 k = transStep_r4_10 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
