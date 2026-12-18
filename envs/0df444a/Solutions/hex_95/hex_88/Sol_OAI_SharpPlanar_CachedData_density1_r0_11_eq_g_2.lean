-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density1_r0_11_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:34:20.741951+00:00
-- url     : https://prove2.me/submissions/3451ea7d-1480-47e9-85a5-dbe1674475f0

import Mathlib
import Definitions.hex_15.hex_98.Def_OAIQ098G393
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
theorem _root_.solution : ∀ k : Fin 16, density1Expr 0 11 k = density1_r0_11 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
