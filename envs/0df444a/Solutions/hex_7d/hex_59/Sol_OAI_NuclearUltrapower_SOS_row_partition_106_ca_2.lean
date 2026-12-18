-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_partition_106_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:29:21.862024+00:00
-- url     : https://prove2.me/submissions/b5221f47-24c4-4f66-a9de-4b96f88c8b5a

import Mathlib
import Definitions.hex_e3.hex_f2.Def_OAIQ229C015
import Definitions.hex_09.hex_1f.Def_OAIQ229C020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

attribute [-instance] _root_.OAI.CoarseAssembly.baseUnionDecidableEq _root_.OAI.CoarseAssembly.vertexUnionDecidableEq _root_.OAI.NuclearUltrapower.strongDualInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SOS
theorem _root_.solution : normalize matLe residualRow106 = normalize matLe rowBuckets106.flatten := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
