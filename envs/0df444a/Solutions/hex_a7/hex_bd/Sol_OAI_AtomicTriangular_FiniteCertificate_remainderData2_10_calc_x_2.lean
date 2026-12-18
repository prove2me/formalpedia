-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.remainderData2_10_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:33:52.264069+00:00
-- url     : https://prove2.me/submissions/639be7cd-da16-43e5-9967-c5fee404e52f

import Mathlib
import Definitions.hex_52.hex_b0.Def_OAIQ257X021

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
