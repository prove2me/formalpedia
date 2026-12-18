-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_37_1.s3_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:03:34.073685+00:00
-- url     : https://prove2.me/submissions/0fc6c3fe-b6f8-4e4a-9359-a6257a4b4f83

import Mathlib
import Definitions.hex_8a.hex_72.Def_OAIQ098G1516
import Definitions.hex_30.hex_2f.Def_OAIQ098G1517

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

namespace tm0_37_1
theorem _root_.solution (i : Fin 16) : chunk 3 i = s3 i := by
  revert i; decide
end tm0_37_1

end SharpPlanar.CachedData

end OAI
end
