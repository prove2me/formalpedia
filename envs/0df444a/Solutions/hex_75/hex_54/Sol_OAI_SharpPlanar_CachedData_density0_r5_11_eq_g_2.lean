-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density0_r5_11_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:31:08.334873+00:00
-- url     : https://prove2.me/submissions/9f710336-1020-4cb1-a110-9e3f2cede1d2

import Mathlib
import Definitions.hex_40.hex_84.Def_OAIQ098G391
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
theorem _root_.solution : ∀ k : Fin 16, density0Expr 5 11 k = density0_r5_11 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
