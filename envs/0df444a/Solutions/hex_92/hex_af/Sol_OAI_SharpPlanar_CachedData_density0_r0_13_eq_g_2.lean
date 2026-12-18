-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density0_r0_13_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:02:45.897039+00:00
-- url     : https://prove2.me/submissions/11cd5a6c-ab52-4af0-b6a3-e63ef47f241b

import Mathlib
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
theorem _root_.solution : ∀ k : Fin 16, density0Expr 0 13 k = density0_r0_13 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
