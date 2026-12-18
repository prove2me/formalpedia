-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm19_0_0_10.s4_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:02:03.720333+00:00
-- url     : https://prove2.me/submissions/efccd4d1-bd50-4d30-a186-abeb2d4f3483

import Mathlib
import Definitions.hex_59.hex_87.Def_OAIQ098G886
import Definitions.hex_21.hex_6a.Def_OAIQ098G892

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
namespace hm19_0_0_10
theorem _root_.solution (i : Fin 16) : chunk 4 i = s4 i := by
  revert i; decide
end hm19_0_0_10
end SharpPlanar.CachedData

end OAI
end
