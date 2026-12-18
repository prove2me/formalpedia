-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density0_r1_12_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:07:48.402607+00:00
-- url     : https://prove2.me/submissions/a3831a43-1702-459a-8674-9614bb39753e

import Mathlib
import Definitions.hex_fc.hex_c9.Def_OAIQ098G387
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397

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
theorem _root_.solution : ∀ k : Fin 16, density0Expr 1 12 k = density0_r1_12 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
