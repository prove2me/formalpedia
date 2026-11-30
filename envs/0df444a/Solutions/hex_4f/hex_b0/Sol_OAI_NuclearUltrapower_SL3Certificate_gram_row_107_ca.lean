-- Prove2me | solution 1 for OAI.NuclearUltrapower.SL3Certificate.gram_row_107_ca
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T05:52:56.507683+00:00
-- url     : https://prove2.me/submissions/4a13920f-c83a-4a39-a4e9-a8daa8b253d1

import Mathlib
import Definitions.hex_4d.hex_47.Def_OAIQ229C004
import Definitions.hex_64.hex_30.Def_OAIQ229C005

section
-- module Solutions.Q229_CA.NuclearUltrapower_SOSCertificate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/- Exact rational SOS data. All asserted computed identities reduce in the
   stock Lean kernel; the numerical program and these literals are untrusted. -/
namespace NuclearUltrapower.SL3Certificate
theorem gram_row_107_ca_oai : columns.map (dot q107) = g107 := by decide +kernel
end NuclearUltrapower.SL3Certificate
end

end OAI
end

theorem solution : type_of% @OAI.NuclearUltrapower.SL3Certificate.gram_row_107_ca_oai := @OAI.NuclearUltrapower.SL3Certificate.gram_row_107_ca_oai
