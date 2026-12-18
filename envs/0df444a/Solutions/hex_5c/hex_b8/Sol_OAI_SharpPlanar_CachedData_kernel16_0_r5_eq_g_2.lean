-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel16_0_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:13:07.886774+00:00
-- url     : https://prove2.me/submissions/910c7a27-5ea7-46bc-baf9-5f5d18629a50

import Mathlib
import Definitions.hex_d2.hex_24.Def_OAIQ098G121
import Definitions.hex_32.hex_31.Def_OAIQ098G302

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
theorem _root_.solution (i k : Fin 16) : kernel16_0Expr 5 i k = kernel16_0_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
