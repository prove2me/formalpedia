-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.bucket_l1_124_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:55:15.002469+00:00
-- url     : https://prove2.me/submissions/fb8e5788-4c3d-4638-af84-424e2eee31eb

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
theorem _root_.solution : intL1 (residualBucket 124) = 301453980 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
