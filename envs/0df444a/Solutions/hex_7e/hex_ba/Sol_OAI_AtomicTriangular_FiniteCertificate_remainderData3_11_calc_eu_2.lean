-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.remainderData3_11_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:32:35.070487+00:00
-- url     : https://prove2.me/submissions/7e5010bb-f73d-4f37-a8ac-7ab04eb1477a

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
theorem _root_.solution (j : Fin 31) : remainderBox 1 1 3 j (taylorNormTable 1 1 j)=remainderData3_11 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
