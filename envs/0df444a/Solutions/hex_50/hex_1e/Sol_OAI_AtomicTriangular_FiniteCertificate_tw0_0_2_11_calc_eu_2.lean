-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tw0_0_2_11_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:08:17.944544+00:00
-- url     : https://prove2.me/submissions/bc1b2f18-a3c8-4557-9074-a57070a16852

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
theorem _root_.solution (j : Fin 31) : taylorWaveBox 0 0 2 11 j = tw0_0_2_11 j := by
  revert j; decide

end AtomicTriangular.FiniteCertificate
end

end OAI
end
