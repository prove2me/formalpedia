-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tw1_1_5_0_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:12.519905+00:00
-- url     : https://prove2.me/submissions/c0de5da7-26d8-4a43-aba9-a3bc52c56ede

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
theorem _root_.solution (j : Fin 31) : taylorWaveBox 1 1 5 0 j = tw1_1_5_0 j := by
  revert j; decide


end AtomicTriangular.FiniteCertificate
end

end OAI
end
