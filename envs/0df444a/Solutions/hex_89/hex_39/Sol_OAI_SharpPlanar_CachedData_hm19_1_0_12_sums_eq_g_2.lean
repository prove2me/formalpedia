-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm19_1_0_12.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:59:25.196205+00:00
-- url     : https://prove2.me/submissions/afebc10b-7c69-49e9-8066-c13361bd071e

import Mathlib
import Definitions.hex_3c.hex_4e.Def_OAIQ098G910
import Definitions.hex_2b.hex_99.Def_OAIQ098G915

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
namespace hm19_1_0_12
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm19_1_0_12
end SharpPlanar.CachedData

end OAI
end
