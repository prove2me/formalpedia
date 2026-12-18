-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.transStep_r3_10_eq_e
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:54:20.659475+00:00
-- url     : https://prove2.me/submissions/cc647930-2dc2-46f0-a053-d1e5e7a715a2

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
theorem _root_.solution : ∀ k : Fin 16, transStepExpr 3 10 k = transStep_r3_10 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
