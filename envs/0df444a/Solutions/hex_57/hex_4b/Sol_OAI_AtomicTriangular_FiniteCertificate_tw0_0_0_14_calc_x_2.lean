-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tw0_0_0_14_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:28:21.163529+00:00
-- url     : https://prove2.me/submissions/8dbb3b17-cacd-4a81-9461-08c05d14eaa8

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
theorem _root_.solution (j : Fin 31) : taylorWaveBox 0 0 0 14 j = tw0_0_0_14 j := by
  revert j; decide

end AtomicTriangular.FiniteCertificate
end

end OAI
end
