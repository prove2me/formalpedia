-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch43_593
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-19T03:07:45.022163+00:00
-- url     : https://prove2.me/submissions/ace1af16-8f64-4989-b1cf-ef2c8721a566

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

theorem _root_.solution : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 10 18 25 degreeUnionState43_593 [25] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end
