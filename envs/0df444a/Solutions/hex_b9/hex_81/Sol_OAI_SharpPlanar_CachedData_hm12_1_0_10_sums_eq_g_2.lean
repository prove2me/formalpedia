-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm12_1_0_10.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:54:16.27907+00:00
-- url     : https://prove2.me/submissions/c356a9ca-30ab-4232-91ff-524fbbb0eaca

import Mathlib
import Definitions.hex_72.hex_06.Def_OAIQ098G798
import Definitions.hex_51.hex_be.Def_OAIQ098G806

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
namespace hm12_1_0_10
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm12_1_0_10
end SharpPlanar.CachedData

end OAI
end
