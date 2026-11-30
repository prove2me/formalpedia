-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch43_69
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-19T03:33:44.62397+00:00
-- url     : https://prove2.me/submissions/85f28c99-8bef-464b-a1a6-3e0039fc4b04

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

theorem _root_.solution : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 6 23 5 degreeUnionState43_69 [5,15] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end
