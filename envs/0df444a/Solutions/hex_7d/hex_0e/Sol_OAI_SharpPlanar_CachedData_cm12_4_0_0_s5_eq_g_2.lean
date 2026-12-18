-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.cm12_4_0_0.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:53:43.3612+00:00
-- url     : https://prove2.me/submissions/bbf1a282-ff63-4065-8c5c-b5d355a4cda4

import Mathlib
import Definitions.hex_a3.hex_24.Def_OAIQ098G109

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
namespace cm12_4_0_0
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end cm12_4_0_0
end SharpPlanar.CachedData

end OAI
end
