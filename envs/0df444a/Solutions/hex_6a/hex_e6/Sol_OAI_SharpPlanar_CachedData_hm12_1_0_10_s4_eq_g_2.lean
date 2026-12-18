-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm12_1_0_10.s4_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:57:51.592357+00:00
-- url     : https://prove2.me/submissions/360a815a-249d-4992-a184-bfaef942c129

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
theorem _root_.solution (i : Fin 16) : chunk 4 i = s4 i := by
  revert i; decide
end hm12_1_0_10
end SharpPlanar.CachedData

end OAI
end
