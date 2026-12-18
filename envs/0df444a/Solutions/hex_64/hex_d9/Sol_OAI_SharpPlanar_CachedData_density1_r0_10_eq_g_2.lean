-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density1_r0_10_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:35:24.2939+00:00
-- url     : https://prove2.me/submissions/d20d2a9f-c83e-473a-b00b-2b458b2b1e78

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
theorem _root_.solution : ∀ k : Fin 16, density1Expr 0 10 k = density1_r0_10 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
