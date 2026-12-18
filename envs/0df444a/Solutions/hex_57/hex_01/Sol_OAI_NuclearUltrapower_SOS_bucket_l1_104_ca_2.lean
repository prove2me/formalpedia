-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.bucket_l1_104_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:55:48.487486+00:00
-- url     : https://prove2.me/submissions/3c43cd11-3f6d-498b-b893-4b2c5ddd19a4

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
theorem _root_.solution : intL1 (residualBucket 104) = 261403910 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
