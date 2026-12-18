-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_36_0.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:53:04.453631+00:00
-- url     : https://prove2.me/submissions/3fd29239-940c-4375-baba-22d6344f2fa5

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
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm0_36_0

end SharpPlanar.CachedData

end OAI
end
