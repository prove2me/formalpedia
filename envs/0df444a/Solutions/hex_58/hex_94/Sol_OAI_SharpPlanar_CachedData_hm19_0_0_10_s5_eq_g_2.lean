-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm19_0_0_10.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:02:45.440793+00:00
-- url     : https://prove2.me/submissions/000ab86f-be2f-4e52-b877-72a587f6f18f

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
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end hm19_0_0_10
end SharpPlanar.CachedData

end OAI
end
