-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel97_1_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:29:22.859147+00:00
-- url     : https://prove2.me/submissions/d582a873-d4eb-4fc7-972e-df48d1ff6c66

import Mathlib
import Definitions.hex_b3.hex_5c.Def_OAIQ098G1455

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
theorem _root_.solution (i k : Fin 16) : kernel97_1Expr 5 i k = kernel97_1_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
