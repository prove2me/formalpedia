-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_60_1.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:09:41.507534+00:00
-- url     : https://prove2.me/submissions/6c20742d-5f0d-45ef-b665-43e394e06a13

import Mathlib
import Definitions.hex_1a.hex_e0.Def_OAIQ098G1513
import Definitions.hex_26.hex_b1.Def_OAIQ098G1529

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

namespace tm0_60_1
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end tm0_60_1

end SharpPlanar.CachedData

end OAI
end
