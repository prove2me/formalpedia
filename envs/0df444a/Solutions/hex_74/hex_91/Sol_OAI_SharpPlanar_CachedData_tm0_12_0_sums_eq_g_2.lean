-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_12_0.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:08:29.126329+00:00
-- url     : https://prove2.me/submissions/9556dbc5-2de5-496f-b2ae-833c0544b956

import Mathlib
import Definitions.hex_ff.hex_35.Def_OAIQ098G1499
import Definitions.hex_3a.hex_c0.Def_OAIQ098G1500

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
namespace tm0_12_0
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm0_12_0

end SharpPlanar.CachedData

end OAI
end
