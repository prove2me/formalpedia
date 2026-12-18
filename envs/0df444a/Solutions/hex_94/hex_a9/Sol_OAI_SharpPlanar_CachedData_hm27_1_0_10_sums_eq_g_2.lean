-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm27_1_0_10.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:13:08.250165+00:00
-- url     : https://prove2.me/submissions/eb7728d9-d73a-4a37-96c4-d301e4bcd2a2

import Mathlib
import Definitions.hex_2d.hex_80.Def_OAIQ098G1081
import Definitions.hex_67.hex_da.Def_OAIQ098G1090

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid Numerical
namespace hm27_1_0_10
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm27_1_0_10
end SharpPlanar.CachedData

end OAI
end
