-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm33_0_0_10.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:14:11.013833+00:00
-- url     : https://prove2.me/submissions/c067a22b-870d-473b-a9ab-9a732b420390

import Mathlib
import Definitions.hex_44.hex_a2.Def_OAIQ098G1143
import Definitions.hex_49.hex_15.Def_OAIQ098G1146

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
namespace hm33_0_0_10
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm33_0_0_10
end SharpPlanar.CachedData

end OAI
end
