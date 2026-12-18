-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.cm13_1_1_1.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:35:40.996865+00:00
-- url     : https://prove2.me/submissions/d87738a2-78cd-485b-be80-b8df001fcf53

import Mathlib
import Definitions.hex_f6.hex_6f.Def_OAIQ098G110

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
namespace cm13_1_1_1
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end cm13_1_1_1
end SharpPlanar.CachedData

end OAI
end
