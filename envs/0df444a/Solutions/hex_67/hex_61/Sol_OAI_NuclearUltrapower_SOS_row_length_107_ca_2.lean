-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_length_107_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:54:04.535748+00:00
-- url     : https://prove2.me/submissions/1bf8f6c7-7904-413c-b232-ac531096d5d6

import Mathlib
import Definitions.hex_09.hex_1f.Def_OAIQ229C020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SOS
theorem _root_.solution : rowBuckets107.length = 128 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
