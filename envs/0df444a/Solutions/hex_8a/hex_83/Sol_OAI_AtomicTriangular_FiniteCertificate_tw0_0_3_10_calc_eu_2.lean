-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tw0_0_3_10_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:09:09.665478+00:00
-- url     : https://prove2.me/submissions/e78a6f8c-3f6f-40b1-b43e-bf0fdece4888

import Mathlib
import Definitions.hex_96.hex_c2.Def_OAIQ334E025

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
theorem _root_.solution (j : Fin 31) : taylorWaveBox 0 0 3 10 j = tw0_0_3_10 j := by
  revert j; decide

end AtomicTriangular.FiniteCertificate
end

end OAI
end
