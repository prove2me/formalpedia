-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm12_1_1_13.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:59:25.195349+00:00
-- url     : https://prove2.me/submissions/2b3635bd-cb35-4ac2-bff9-f50fbc7e3e5c

import Mathlib
import Definitions.hex_13.hex_33.Def_OAIQ098G813
import Definitions.hex_a7.hex_03.Def_OAIQ098G818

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
namespace hm12_1_1_13
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end hm12_1_1_13
end SharpPlanar.CachedData

end OAI
end
