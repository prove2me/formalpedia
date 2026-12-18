-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_length_10_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:01:38.894683+00:00
-- url     : https://prove2.me/submissions/7f130fa0-49fb-4cc6-b946-d7ac5663f42c

import Mathlib
import Definitions.hex_b0.hex_6a.Def_OAIQ229C003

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
theorem _root_.solution : rowBuckets10.length = 128 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
