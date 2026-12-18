-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.transStep_r2_15_eq_e
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:54:16.418567+00:00
-- url     : https://prove2.me/submissions/8db56bd1-1c31-4c1c-9efc-9362231f9ae1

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
theorem _root_.solution : ∀ k : Fin 16, transStepExpr 2 15 k = transStep_r2_15 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
