-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm27_0_0_10.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:09:59.770761+00:00
-- url     : https://prove2.me/submissions/1e57fe13-86fc-42fd-aa07-93d1f35d23ed

import Mathlib
import Definitions.hex_16.hex_6d.Def_OAIQ098G1071
import Definitions.hex_6b.hex_c3.Def_OAIQ098G1073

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
namespace hm27_0_0_10
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm27_0_0_10
end SharpPlanar.CachedData

end OAI
end
