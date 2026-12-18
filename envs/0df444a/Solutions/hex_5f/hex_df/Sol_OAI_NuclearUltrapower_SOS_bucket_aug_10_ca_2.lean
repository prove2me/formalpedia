-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.bucket_aug_10_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:00:54.923948+00:00
-- url     : https://prove2.me/submissions/8758ea97-5bf0-424b-8df3-3cfd4ebcfbc6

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
theorem _root_.solution : ((residualBucket 10).map Prod.snd).sum = -110131670 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
