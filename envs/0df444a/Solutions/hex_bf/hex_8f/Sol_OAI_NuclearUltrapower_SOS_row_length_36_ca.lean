-- Prove2me | solution 1 for OAI.NuclearUltrapower.SOS.row_length_36_ca
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-13T11:48:20.259913+00:00
-- url     : https://prove2.me/submissions/72d77c09-bf68-4724-90c8-5a0e09fbaea2

import Mathlib
import Definitions.hex_a4.hex_22.Def_OAIQ229C021

section
-- module Solutions.Q229_CA.NuclearUltrapower_SOSResidual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SOS
theorem row_length_36_ca_oai : rowBuckets36.length = 128 := by decide +kernel
end NuclearUltrapower.SOS
end

end OAI
end

theorem solution : type_of% @OAI.NuclearUltrapower.SOS.row_length_36_ca_oai := @OAI.NuclearUltrapower.SOS.row_length_36_ca_oai
