-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tr0_0_0_9_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:35:41.504507+00:00
-- url     : https://prove2.me/submissions/d9fa0eb5-df1d-4d55-b104-c654787d6aa3

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023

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

theorem _root_.solution (r : Fin 8) : taylorRowBox 0 0 0 9 r = tr0_0_0_9 r := by
  revert r; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
