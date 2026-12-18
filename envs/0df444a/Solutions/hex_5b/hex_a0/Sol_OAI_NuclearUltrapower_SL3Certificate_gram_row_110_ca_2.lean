-- Prove2me | solution 2 for OAI.NuclearUltrapower.SL3Certificate.gram_row_110_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:28:22.288331+00:00
-- url     : https://prove2.me/submissions/8130818b-f4c1-4416-9782-dd63df5e9704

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
theorem _root_.solution : columns.map (dot q110) = g110 := by
  decide
end NuclearUltrapower.SL3Certificate
end

end OAI
end
