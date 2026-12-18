-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density0_r2_11_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:08:17.531428+00:00
-- url     : https://prove2.me/submissions/97897304-9795-4052-a06b-25d8370e6f97

import Mathlib
import Definitions.hex_11.hex_7b.Def_OAIQ098G388
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397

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
theorem _root_.solution : ∀ k : Fin 16, density0Expr 2 11 k = density0_r2_11 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
