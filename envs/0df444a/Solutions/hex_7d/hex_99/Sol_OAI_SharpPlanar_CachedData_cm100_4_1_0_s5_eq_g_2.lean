-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.cm100_4_1_0.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:20:04.340167+00:00
-- url     : https://prove2.me/submissions/0a284e19-979d-4601-8595-f5db30657891

import Mathlib
import Definitions.hex_33.hex_a5.Def_OAIQ098G106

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
namespace cm100_4_1_0
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end cm100_4_1_0
end SharpPlanar.CachedData

end OAI
end
