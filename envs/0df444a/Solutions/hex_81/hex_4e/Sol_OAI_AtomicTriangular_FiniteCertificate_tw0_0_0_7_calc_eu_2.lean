-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tw0_0_0_7_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:34:51.371366+00:00
-- url     : https://prove2.me/submissions/2ed2ecd8-1c46-4cde-acb9-cf7f2660491d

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
theorem _root_.solution (j : Fin 31) : taylorWaveBox 0 0 0 7 j = tw0_0_0_7 j := by
  revert j; decide

end AtomicTriangular.FiniteCertificate
end

end OAI
end
