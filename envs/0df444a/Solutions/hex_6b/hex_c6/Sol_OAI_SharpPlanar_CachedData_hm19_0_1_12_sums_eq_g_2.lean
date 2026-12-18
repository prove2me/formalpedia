-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm19_0_1_12.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:58:49.609631+00:00
-- url     : https://prove2.me/submissions/c684b29e-6858-4c3b-8e13-469f817aac7d

import Mathlib
import Definitions.hex_a3.hex_ec.Def_OAIQ098G895
import Definitions.hex_8a.hex_93.Def_OAIQ098G904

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
namespace hm19_0_1_12
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm19_0_1_12
end SharpPlanar.CachedData

end OAI
end
