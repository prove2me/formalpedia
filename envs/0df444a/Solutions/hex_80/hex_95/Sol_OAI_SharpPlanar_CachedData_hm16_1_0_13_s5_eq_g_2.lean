-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm16_1_0_13.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:26:20.349686+00:00
-- url     : https://prove2.me/submissions/c59dbec1-4c6b-4527-a473-e5716b8a33f2

import Mathlib
import Definitions.hex_31.hex_7f.Def_OAIQ098G877
import Definitions.hex_d1.hex_35.Def_OAIQ098G883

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
namespace hm16_1_0_13
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end hm16_1_0_13
end SharpPlanar.CachedData

end OAI
end
