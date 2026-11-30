-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch43_461
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-19T03:08:56.336725+00:00
-- url     : https://prove2.me/submissions/617f4ec1-de47-4dcb-a842-939ce26c772c

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace UniversalTensorSquare

theorem _root_.solution : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 8 11 16 degreeUnionState43_461 [16,16] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end
