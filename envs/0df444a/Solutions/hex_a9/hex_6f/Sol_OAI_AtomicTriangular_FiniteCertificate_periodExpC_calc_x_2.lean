-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.periodExpC_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:20:24.567843+00:00
-- url     : https://prove2.me/submissions/ca442ae5-71a6-4ee8-93d4-ca3c7cb18a1a

import Mathlib
import Definitions.hex_d5.hex_0b.Def_OAIQ257X005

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
open Construction AtomicTriangular.Interval
theorem _root_.solution (j : Fin 31) : (CI.ofReal ((envelopePhase10 j).re.mul (RI.point 36))).exp.re=periodExpC j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
