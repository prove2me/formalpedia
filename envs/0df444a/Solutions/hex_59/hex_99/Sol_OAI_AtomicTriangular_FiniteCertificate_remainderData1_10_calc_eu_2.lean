-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.remainderData1_10_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:54:21.2167+00:00
-- url     : https://prove2.me/submissions/1c05249e-3ad0-479f-8053-eff5bc4e075d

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
theorem _root_.solution (j : Fin 31) : remainderBox 1 0 1 j (taylorNormTable 1 0 j)=remainderData1_10 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
