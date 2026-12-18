-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density0_r3_10_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:09:09.057541+00:00
-- url     : https://prove2.me/submissions/48cb34ee-8d64-47dc-a6f0-b73989ac775a

import Mathlib
import Definitions.hex_ea.hex_e4.Def_OAIQ098G389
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
theorem _root_.solution : ∀ k : Fin 16, density0Expr 3 10 k = density0_r3_10 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
