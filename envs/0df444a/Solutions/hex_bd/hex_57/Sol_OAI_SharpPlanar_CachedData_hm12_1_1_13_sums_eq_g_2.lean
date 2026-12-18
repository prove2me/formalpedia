-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm12_1_1_13.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:54:20.659828+00:00
-- url     : https://prove2.me/submissions/99fab1e6-f959-41a2-b1a3-d780c08b5b36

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
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm12_1_1_13
end SharpPlanar.CachedData

end OAI
end
