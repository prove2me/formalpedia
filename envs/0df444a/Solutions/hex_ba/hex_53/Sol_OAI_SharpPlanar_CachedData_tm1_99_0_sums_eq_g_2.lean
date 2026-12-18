-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_99_0.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:02:03.781174+00:00
-- url     : https://prove2.me/submissions/1c72f1d3-2abd-470e-87a8-672435005716

import Mathlib
import Definitions.hex_5c.hex_58.Def_OAIQ098G1588
import Definitions.hex_3a.hex_e7.Def_OAIQ098G1594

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

namespace tm1_99_0
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm1_99_0

end SharpPlanar.CachedData

end OAI
end
