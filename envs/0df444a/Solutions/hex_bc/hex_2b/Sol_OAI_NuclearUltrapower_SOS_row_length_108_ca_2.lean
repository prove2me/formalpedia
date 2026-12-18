-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_length_108_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:54:19.581373+00:00
-- url     : https://prove2.me/submissions/fd1027ae-368c-441e-8dc6-90a36d7137a9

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
theorem _root_.solution : rowBuckets108.length = 128 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
