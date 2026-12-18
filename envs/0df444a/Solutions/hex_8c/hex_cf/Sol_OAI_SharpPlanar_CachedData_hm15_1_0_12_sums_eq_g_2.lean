-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm15_1_0_12.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:03:32.150283+00:00
-- url     : https://prove2.me/submissions/58e80f44-1914-4491-9bf3-0f3496f958b0

import Mathlib
import Definitions.hex_ab.hex_48.Def_OAIQ098G846
import Definitions.hex_3c.hex_a8.Def_OAIQ098G853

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
namespace hm15_1_0_12
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm15_1_0_12
end SharpPlanar.CachedData

end OAI
end
