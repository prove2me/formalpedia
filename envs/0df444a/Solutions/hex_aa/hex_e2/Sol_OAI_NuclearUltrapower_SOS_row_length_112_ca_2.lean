-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_length_112_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:58:21.827295+00:00
-- url     : https://prove2.me/submissions/3eb8caa1-6d58-4422-b2de-33be1a34bbb1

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
theorem _root_.solution : rowBuckets112.length = 128 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
