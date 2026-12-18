-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density1_r4_13_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:57:52.772642+00:00
-- url     : https://prove2.me/submissions/e7fb5289-4293-4041-8530-c76cc27a114a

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
theorem _root_.solution : ∀ k : Fin 16, density1Expr 4 13 k = density1_r4_13 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
