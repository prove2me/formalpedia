-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm21_1_0_10.s3_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:09:08.568691+00:00
-- url     : https://prove2.me/submissions/f6cb9c82-1ea7-40b5-96bd-80c789ff9d60

import Mathlib
import Definitions.hex_bf.hex_ea.Def_OAIQ098G1028
import Definitions.hex_12.hex_ca.Def_OAIQ098G1030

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
namespace hm21_1_0_10
theorem _root_.solution (i : Fin 16) : chunk 3 i = s3 i := by
  revert i; decide
end hm21_1_0_10
end SharpPlanar.CachedData

end OAI
end
