-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.transStep_r0_13_eq_e
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:20:05.29814+00:00
-- url     : https://prove2.me/submissions/d77369c1-f882-4117-bf0c-0b936eb65579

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
theorem _root_.solution : ∀ k : Fin 16, transStepExpr 0 13 k = transStep_r0_13 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
