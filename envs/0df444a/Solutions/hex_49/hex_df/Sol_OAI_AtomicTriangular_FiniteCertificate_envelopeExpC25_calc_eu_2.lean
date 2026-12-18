-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.envelopeExpC25_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:26:21.695973+00:00
-- url     : https://prove2.me/submissions/07b9f631-2b14-49ae-8ebf-7bd47486337d

import Mathlib
import Definitions.hex_7e.hex_ea.Def_OAIQ334E005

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
theorem _root_.solution (j : Fin 31) : (CI.ofReal (((envelopePhase10 j).re.neg).neg.mul (RI.point 25))).exp.re=envelopeExpC25 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
