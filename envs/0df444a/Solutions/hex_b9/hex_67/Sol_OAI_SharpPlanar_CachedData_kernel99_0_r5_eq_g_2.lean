-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel99_0_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:36:06.82652+00:00
-- url     : https://prove2.me/submissions/f534179d-5fbf-405a-9466-129d69a69236

import Mathlib
import Definitions.hex_58.hex_68.Def_OAIQ098G1458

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
theorem _root_.solution (i k : Fin 16) : kernel99_0Expr 5 i k = kernel99_0_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
