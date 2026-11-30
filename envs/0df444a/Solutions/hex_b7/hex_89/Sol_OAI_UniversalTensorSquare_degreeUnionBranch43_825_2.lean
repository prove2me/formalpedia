-- Prove2me | solution 2 for OAI.UniversalTensorSquare.degreeUnionBranch43_825
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-19T04:23:20.757717+00:00
-- url     : https://prove2.me/submissions/ab8232fc-9362-4d82-864b-7c30a8a72d73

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

theorem _root_.solution : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 15 29 14 degreeUnionState43_825 [14] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end
