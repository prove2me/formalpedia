-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_802
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-19T04:05:33.191198+00:00
-- url     : https://prove2.me/submissions/ada194c5-9a74-454b-8f2d-357255f65df9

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

theorem _root_.solution : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 11 37 12 degreeUnionState62_802 [12,13] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end
