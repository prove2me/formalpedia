-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm24_0_1_11.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:31:54.733133+00:00
-- url     : https://prove2.me/submissions/31d77cdc-e0e2-4172-9a42-1ce5d11d14d9

import Mathlib
import Definitions.hex_ad.hex_4d.Def_OAIQ098G1020
import Definitions.hex_fd.hex_11.Def_OAIQ098G1044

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
namespace hm24_0_1_11
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm24_0_1_11
end SharpPlanar.CachedData

end OAI
end
