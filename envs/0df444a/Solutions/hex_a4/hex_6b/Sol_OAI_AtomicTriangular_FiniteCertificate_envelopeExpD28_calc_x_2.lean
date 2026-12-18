-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.envelopeExpD28_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:20:24.479219+00:00
-- url     : https://prove2.me/submissions/e279c9d5-ea43-44e8-98e3-ba97b54cc485

import Mathlib
import Definitions.hex_17.hex_55.Def_OAIQ257X004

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
theorem _root_.solution (j : Fin 31) : (CI.ofReal (((envelopePhase00 j).re.neg).neg.mul (RI.point 28))).exp.re=envelopeExpD28 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
