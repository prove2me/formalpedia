-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel37_0_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:53:04.948485+00:00
-- url     : https://prove2.me/submissions/f00240aa-7413-43fc-afb9-2aeb20587701

import Mathlib
import Definitions.hex_c9.hex_48.Def_OAIQ098G608
import Definitions.hex_9e.hex_82.Def_OAIQ098G1420

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
theorem _root_.solution (i k : Fin 16) : kernel37_0Expr 5 i k = kernel37_0_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
