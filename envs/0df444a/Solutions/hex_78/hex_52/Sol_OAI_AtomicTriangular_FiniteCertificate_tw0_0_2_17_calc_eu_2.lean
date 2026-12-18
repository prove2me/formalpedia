-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tw0_0_2_17_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:13:08.375952+00:00
-- url     : https://prove2.me/submissions/9590e62e-296b-4f4e-ba69-9114fcf29a65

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
theorem _root_.solution (j : Fin 31) : taylorWaveBox 0 0 2 17 j = tw0_0_2_17 j := by
  revert j; decide

end AtomicTriangular.FiniteCertificate
end

end OAI
end
