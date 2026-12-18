-- Prove2me | solution 2 for OAI.NuclearUltrapower.SL3Certificate.gram_row_100_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:21:02.886839+00:00
-- url     : https://prove2.me/submissions/a6b32cdd-d4b3-4965-99dd-80ecb6f4ade8

import Mathlib
import Definitions.hex_4d.hex_47.Def_OAIQ229C004

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SL3Certificate
theorem _root_.solution : columns.map (dot q100) = g100 := by
  decide
end NuclearUltrapower.SL3Certificate
end

end OAI
end
