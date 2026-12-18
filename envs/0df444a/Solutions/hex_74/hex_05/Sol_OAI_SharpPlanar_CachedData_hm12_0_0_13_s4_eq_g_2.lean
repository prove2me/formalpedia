-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm12_0_0_13.s4_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:54:15.653611+00:00
-- url     : https://prove2.me/submissions/d9d5fc7c-d1e4-4beb-8f5e-eed817e470b4

import Mathlib
import Definitions.hex_c0.hex_c8.Def_OAIQ098G783
import Definitions.hex_53.hex_96.Def_OAIQ098G788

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
namespace hm12_0_0_13
theorem _root_.solution (i : Fin 16) : chunk 4 i = s4 i := by
  revert i; decide
end hm12_0_0_13
end SharpPlanar.CachedData

end OAI
end
