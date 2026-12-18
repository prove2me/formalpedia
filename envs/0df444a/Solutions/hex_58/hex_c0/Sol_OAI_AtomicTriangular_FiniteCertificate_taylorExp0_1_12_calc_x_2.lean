-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.taylorExp0_1_12_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:28:21.693775+00:00
-- url     : https://prove2.me/submissions/4c6e60a0-2606-450d-bbb0-ab00d6bed6bf

import Mathlib
import Definitions.hex_01.hex_03.Def_OAIQ257X020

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
theorem _root_.solution (j : Fin 31) : ((taylorPhase0_1 j).mul (CI.point 12)).exp = taylorExp0_1_12 j := by
  revert j; decide

end AtomicTriangular.FiniteCertificate
end

end OAI
end
