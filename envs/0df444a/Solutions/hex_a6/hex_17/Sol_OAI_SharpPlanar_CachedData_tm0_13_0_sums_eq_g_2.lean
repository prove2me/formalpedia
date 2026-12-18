-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_13_0.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:07:47.21518+00:00
-- url     : https://prove2.me/submissions/85da4392-d561-46e9-a254-4eef33bc218b

import Mathlib
import Definitions.hex_8d.hex_ef.Def_OAIQ098G1456
import Definitions.hex_ff.hex_35.Def_OAIQ098G1499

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
namespace tm0_13_0
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm0_13_0

end SharpPlanar.CachedData

end OAI
end
