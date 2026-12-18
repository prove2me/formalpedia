-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_36_0.s4_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:31:07.863625+00:00
-- url     : https://prove2.me/submissions/adcb5ea8-60ea-4bab-9971-2f4ff4902d57

import Mathlib
import Definitions.hex_b5.hex_11.Def_OAIQ098G1510
import Definitions.hex_1a.hex_e0.Def_OAIQ098G1513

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
namespace tm0_36_0
theorem _root_.solution (i : Fin 16) : chunk 4 i = s4 i := by
  revert i; decide
end tm0_36_0

end SharpPlanar.CachedData

end OAI
end
