-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_28_1.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:55:49.6625+00:00
-- url     : https://prove2.me/submissions/ca3c5bd4-da93-46ee-a464-0b9637ec7161

import Mathlib
import Definitions.hex_9e.hex_49.Def_OAIQ098G1552
import Definitions.hex_9c.hex_91.Def_OAIQ098G1561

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

namespace tm1_28_1
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end tm1_28_1

end SharpPlanar.CachedData

end OAI
end
