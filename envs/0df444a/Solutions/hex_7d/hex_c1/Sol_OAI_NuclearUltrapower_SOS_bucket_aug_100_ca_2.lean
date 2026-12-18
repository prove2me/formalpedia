-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.bucket_aug_100_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:08:24.965135+00:00
-- url     : https://prove2.me/submissions/3502d232-1f9f-4152-b0a6-308b9c04a9f5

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
theorem _root_.solution : ((residualBucket 100).map Prod.snd).sum = -14017540 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
