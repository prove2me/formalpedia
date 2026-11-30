-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch43_707
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-19T03:33:33.804133+00:00
-- url     : https://prove2.me/submissions/8894b653-7022-47ed-8af5-77b3cb72492b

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

theorem _root_.solution : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 12 25 18 degreeUnionState43_707 [18] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end
