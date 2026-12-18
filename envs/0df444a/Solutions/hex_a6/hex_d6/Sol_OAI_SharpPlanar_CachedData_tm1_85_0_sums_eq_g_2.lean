-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_85_0.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:01:40.006399+00:00
-- url     : https://prove2.me/submissions/f2eea24f-37fd-4560-89c5-5abc438ae000

import Mathlib
import Definitions.hex_eb.hex_ff.Def_OAIQ098G1587
import Definitions.hex_56.hex_98.Def_OAIQ098G1589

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

namespace tm1_85_0
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm1_85_0

end SharpPlanar.CachedData

end OAI
end
