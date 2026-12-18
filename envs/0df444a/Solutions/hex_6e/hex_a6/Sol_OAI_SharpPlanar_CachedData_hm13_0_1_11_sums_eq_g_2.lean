-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm13_0_1_11.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:56:47.333439+00:00
-- url     : https://prove2.me/submissions/862e492f-6a04-4507-8242-a7520768db6e

import Mathlib
import Definitions.hex_1a.hex_01.Def_OAIQ098G794
import Definitions.hex_04.hex_8c.Def_OAIQ098G826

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
namespace hm13_0_1_11
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm13_0_1_11
end SharpPlanar.CachedData

end OAI
end
