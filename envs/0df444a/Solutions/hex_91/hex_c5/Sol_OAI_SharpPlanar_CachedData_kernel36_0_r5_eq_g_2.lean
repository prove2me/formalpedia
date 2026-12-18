-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel36_0_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:31:08.439011+00:00
-- url     : https://prove2.me/submissions/6595fc0e-6969-4f4c-a685-dafe792f50c7

import Mathlib
import Definitions.hex_c9.hex_48.Def_OAIQ098G608
import Definitions.hex_5e.hex_89.Def_OAIQ098G1417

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
theorem _root_.solution (i k : Fin 16) : kernel36_0Expr 5 i k = kernel36_0_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
