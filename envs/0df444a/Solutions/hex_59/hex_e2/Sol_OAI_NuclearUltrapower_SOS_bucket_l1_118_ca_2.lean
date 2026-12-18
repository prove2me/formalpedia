-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.bucket_l1_118_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:35:25.528024+00:00
-- url     : https://prove2.me/submissions/15bf51f9-17b9-48a2-8dd1-c8d3db8d6382

import Mathlib
import Definitions.hex_4f.hex_c0.Def_OAIQ229C027

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

attribute [-instance] _root_.OAI.NuclearUltrapower.strongDualInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SOS
theorem _root_.solution : intL1 (residualBucket 118) = 304887660 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
