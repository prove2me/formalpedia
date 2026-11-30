-- Prove2me | solution 1 for OAI.NuclearUltrapower.SOS.row_length_84_ca
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T07:58:05.927203+00:00
-- url     : https://prove2.me/submissions/a8cc974b-6498-4187-a0dc-fec15b1ad7aa

import Mathlib
import Definitions.hex_92.hex_65.Def_OAIQ229C022

section
-- module Solutions.Q229_CA.NuclearUltrapower_SOSResidual
attribute [-instance] _root_.OAI.NuclearUltrapower.strongDualInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SOS
theorem row_length_84_ca_oai : rowBuckets84.length = 128 := by decide +kernel
end NuclearUltrapower.SOS
end

end OAI
end

theorem solution : type_of% @OAI.NuclearUltrapower.SOS.row_length_84_ca_oai := @OAI.NuclearUltrapower.SOS.row_length_84_ca_oai
