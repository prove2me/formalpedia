-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_length_13_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:02:44.760176+00:00
-- url     : https://prove2.me/submissions/d01584d3-571a-4675-b3b6-2320db92c074

import Mathlib
import Definitions.hex_e3.hex_c1.Def_OAIQ229C013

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
theorem _root_.solution : rowBuckets13.length = 128 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
