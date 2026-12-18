-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_length_117_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:56:28.046502+00:00
-- url     : https://prove2.me/submissions/6dd5c7cb-31ec-4a32-baf2-92a146639759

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
theorem _root_.solution : rowBuckets117.length = 128 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
