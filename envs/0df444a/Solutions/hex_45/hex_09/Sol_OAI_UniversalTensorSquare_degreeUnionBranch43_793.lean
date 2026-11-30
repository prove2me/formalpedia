-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch43_793
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-19T03:37:18.879177+00:00
-- url     : https://prove2.me/submissions/9686d068-bb3a-4807-aca3-5e734e9d2031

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

theorem _root_.solution : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 14 20 23 degreeUnionState43_793 [23] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end
