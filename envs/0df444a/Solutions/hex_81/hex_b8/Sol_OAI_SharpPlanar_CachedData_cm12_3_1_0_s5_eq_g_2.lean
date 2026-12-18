-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.cm12_3_1_0.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:35:24.270627+00:00
-- url     : https://prove2.me/submissions/ef765b90-994b-4096-be37-f2cff81aa3d0

import Mathlib
import Definitions.hex_cb.hex_90.Def_OAIQ098G108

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
namespace cm12_3_1_0
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end cm12_3_1_0
end SharpPlanar.CachedData

end OAI
end
