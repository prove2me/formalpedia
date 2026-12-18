-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tw0_0_0_2_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:30:17.562485+00:00
-- url     : https://prove2.me/submissions/c6e7f0e0-f784-4268-9ef3-cad3b4da2d9c

import Mathlib
import Definitions.hex_e0.hex_6a.Def_OAIQ257X025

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
theorem _root_.solution (j : Fin 31) : taylorWaveBox 0 0 0 2 j = tw0_0_0_2 j := by
  revert j; decide

end AtomicTriangular.FiniteCertificate
end

end OAI
end
