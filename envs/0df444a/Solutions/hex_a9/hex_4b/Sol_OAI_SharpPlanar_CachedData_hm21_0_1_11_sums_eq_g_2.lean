-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm21_0_1_11.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:28:43.015249+00:00
-- url     : https://prove2.me/submissions/2bc7192f-0e37-4759-83ee-6f7306c0802a

import Mathlib
import Definitions.hex_db.hex_65.Def_OAIQ098G1013
import Definitions.hex_ad.hex_4d.Def_OAIQ098G1020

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
namespace hm21_0_1_11
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm21_0_1_11
end SharpPlanar.CachedData

end OAI
end
