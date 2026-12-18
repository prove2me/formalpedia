-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.taylorExp1_1_12_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:34:51.802068+00:00
-- url     : https://prove2.me/submissions/fc277e1b-a836-49ed-b934-69be620246de

import Mathlib
import Definitions.hex_01.hex_03.Def_OAIQ257X020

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
theorem _root_.solution (j : Fin 31) : ((taylorPhase1_1 j).mul (CI.point 12)).exp = taylorExp1_1_12 j := by
  revert j; decide

end AtomicTriangular.FiniteCertificate
end

end OAI
end
