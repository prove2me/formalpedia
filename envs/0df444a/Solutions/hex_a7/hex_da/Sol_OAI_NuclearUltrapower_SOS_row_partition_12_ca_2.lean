-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_partition_12_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:04:06.238492+00:00
-- url     : https://prove2.me/submissions/0589d924-c0c2-4105-9222-15d7eaae6dc7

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
theorem _root_.solution : normalize matLe residualRow12 = normalize matLe rowBuckets12.flatten := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
