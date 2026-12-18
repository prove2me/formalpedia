-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.bucket_aug_101_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:20:26.014711+00:00
-- url     : https://prove2.me/submissions/1ff08e5b-0ba8-4599-8f9c-01f3496a3887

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
theorem _root_.solution : ((residualBucket 101).map Prod.snd).sum = -104584660 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
