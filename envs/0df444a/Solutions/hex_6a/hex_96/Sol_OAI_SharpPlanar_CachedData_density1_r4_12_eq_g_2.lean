-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density1_r4_12_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:54:16.234089+00:00
-- url     : https://prove2.me/submissions/9bc946cf-4ec8-4422-b2cf-f2ce6d19aadc

import Mathlib
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397
import Definitions.hex_5e.hex_ec.Def_OAIQ098G404

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
theorem _root_.solution : ∀ k : Fin 16, density1Expr 4 12 k = density1_r4_12 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
