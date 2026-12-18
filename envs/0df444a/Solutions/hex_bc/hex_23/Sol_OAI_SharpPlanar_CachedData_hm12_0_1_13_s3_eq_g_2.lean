-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm12_0_1_13.s3_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:54:20.106006+00:00
-- url     : https://prove2.me/submissions/7c6b9adf-09e8-4013-a917-dc3a74c5279f

import Mathlib
import Definitions.hex_c0.hex_c8.Def_OAIQ098G783
import Definitions.hex_bc.hex_75.Def_OAIQ098G796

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
namespace hm12_0_1_13
theorem _root_.solution (i : Fin 16) : chunk 3 i = s3 i := by
  revert i; decide
end hm12_0_1_13
end SharpPlanar.CachedData

end OAI
end
