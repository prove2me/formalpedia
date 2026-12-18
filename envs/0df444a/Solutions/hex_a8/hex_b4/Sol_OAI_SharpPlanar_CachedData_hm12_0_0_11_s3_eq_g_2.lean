-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm12_0_0_11.s3_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:35:24.248889+00:00
-- url     : https://prove2.me/submissions/faa3c3a5-8416-42ca-a576-f79ee54bd8d1

import Mathlib
import Definitions.hex_c0.hex_c8.Def_OAIQ098G783
import Definitions.hex_0d.hex_db.Def_OAIQ098G787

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
namespace hm12_0_0_11
theorem _root_.solution (i : Fin 16) : chunk 3 i = s3 i := by
  revert i; decide
end hm12_0_0_11
end SharpPlanar.CachedData

end OAI
end
