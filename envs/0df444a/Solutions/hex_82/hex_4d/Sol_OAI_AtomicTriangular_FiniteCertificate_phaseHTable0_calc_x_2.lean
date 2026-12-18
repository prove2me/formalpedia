-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.phaseHTable0_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:20:24.493176+00:00
-- url     : https://prove2.me/submissions/d41f59cd-83a0-4df6-a645-10440a76d9e9

import Mathlib
import Definitions.hex_9d.hex_22.Def_OAIQ257X008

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
theorem _root_.solution (j : Fin 31) : wavePhaseBox 0 1 j = phaseHTable0 j := by
  revert j; decide

end AtomicTriangular.FiniteCertificate
end

end OAI
end
