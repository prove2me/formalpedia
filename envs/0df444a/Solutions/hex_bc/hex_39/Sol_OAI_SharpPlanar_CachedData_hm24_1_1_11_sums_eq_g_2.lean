-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm24_1_1_11.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:33:51.130053+00:00
-- url     : https://prove2.me/submissions/966def06-06c1-4aa3-8010-a9522c0505f4

import Mathlib
import Definitions.hex_37.hex_45.Def_OAIQ098G1038
import Definitions.hex_02.hex_cb.Def_OAIQ098G1051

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
namespace hm24_1_1_11
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm24_1_1_11
end SharpPlanar.CachedData

end OAI
end
