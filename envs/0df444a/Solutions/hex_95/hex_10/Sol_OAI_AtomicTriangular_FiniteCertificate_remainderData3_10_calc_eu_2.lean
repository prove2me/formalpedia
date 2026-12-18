-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.remainderData3_10_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:28:43.503768+00:00
-- url     : https://prove2.me/submissions/1138febf-7483-4f9a-9226-84c7f95e6f4e

import Mathlib
import Definitions.hex_66.hex_bb.Def_OAIQ334E021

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
theorem _root_.solution (j : Fin 31) : remainderBox 1 0 3 j (taylorNormTable 1 0 j)=remainderData3_10 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
