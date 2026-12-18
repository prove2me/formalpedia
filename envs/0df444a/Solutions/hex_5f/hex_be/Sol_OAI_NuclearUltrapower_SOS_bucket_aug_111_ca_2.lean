-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.bucket_aug_111_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:57:48.530683+00:00
-- url     : https://prove2.me/submissions/57be4273-0c6c-4e6f-882e-ad1a1f206a3d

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
theorem _root_.solution : ((residualBucket 111).map Prod.snd).sum = -180180340 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
