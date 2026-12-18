-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.cm4_3_0_0.s4_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:54:20.683993+00:00
-- url     : https://prove2.me/submissions/1ddc84b4-e69b-4484-8a1b-99783af85f50

import Mathlib
import Definitions.hex_eb.hex_d4.Def_OAIQ098G042
import Definitions.hex_e0.hex_09.Def_OAIQ098G047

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
namespace cm4_3_0_0
theorem _root_.solution (i : Fin 16) : chunk 4 i = s4 i := by
  revert i; decide
end cm4_3_0_0
end SharpPlanar.CachedData

end OAI
end
