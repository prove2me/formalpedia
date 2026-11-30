-- Prove2me | solution 1 for OAI.NuclearUltrapower.SOS.row_partition_100_ca
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T18:04:49.253678+00:00
-- url     : https://prove2.me/submissions/fdcf678a-60fe-4516-8098-34ee02379332

import Mathlib
import Definitions.hex_e3.hex_f2.Def_OAIQ229C015

section
-- module Solutions.Q229_CA.NuclearUltrapower_SOSResidual
attribute [-instance] _root_.OAI.CoarseAssembly.baseUnionDecidableEq _root_.OAI.CoarseAssembly.vertexUnionDecidableEq _root_.OAI.NuclearUltrapower.strongDualInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SOS
theorem row_partition_100_ca_oai : normalize matLe residualRow100 = normalize matLe rowBuckets100.flatten := by decide +kernel
end NuclearUltrapower.SOS
end

end OAI
end

theorem solution : type_of% @OAI.NuclearUltrapower.SOS.row_partition_100_ca_oai := @OAI.NuclearUltrapower.SOS.row_partition_100_ca_oai
