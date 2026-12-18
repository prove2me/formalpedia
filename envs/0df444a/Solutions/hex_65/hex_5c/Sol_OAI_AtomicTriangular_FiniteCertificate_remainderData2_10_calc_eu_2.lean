-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.remainderData2_10_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:58:49.559386+00:00
-- url     : https://prove2.me/submissions/b15a0728-daa0-4f4d-a404-d974dd104043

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
theorem _root_.solution (j : Fin 31) : remainderBox 1 0 2 j (taylorNormTable 1 0 j)=remainderData2_10 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
