-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.transStep_r5_12_eq_e
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:03:32.135494+00:00
-- url     : https://prove2.me/submissions/583a15f0-6033-4fb6-bc13-cfc9f3212de7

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
theorem _root_.solution : ∀ k : Fin 16, transStepExpr 5 12 k = transStep_r5_12 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
