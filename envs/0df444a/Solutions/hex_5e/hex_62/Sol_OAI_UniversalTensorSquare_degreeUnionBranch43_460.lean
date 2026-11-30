-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch43_460
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-19T03:09:01.884187+00:00
-- url     : https://prove2.me/submissions/89919594-1529-4854-85c6-89abefb877b3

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

theorem _root_.solution : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 8 12 15 degreeUnionState43_460 [15,16] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end
