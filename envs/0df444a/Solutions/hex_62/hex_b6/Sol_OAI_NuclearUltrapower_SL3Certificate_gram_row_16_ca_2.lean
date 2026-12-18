-- Prove2me | solution 2 for OAI.NuclearUltrapower.SL3Certificate.gram_row_16_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:53:52.797494+00:00
-- url     : https://prove2.me/submissions/8b6862af-f749-4f93-845b-ca18d81abce1

import Mathlib
import Definitions.hex_4d.hex_47.Def_OAIQ229C004
import Definitions.hex_64.hex_30.Def_OAIQ229C005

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
theorem _root_.solution : columns.map (dot q16) = g16 := by
  decide
end NuclearUltrapower.SL3Certificate
end

end OAI
end
