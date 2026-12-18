-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tr0_0_0_13_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:33:51.710463+00:00
-- url     : https://prove2.me/submissions/cddcb705-d657-4c9a-81bf-e96973aa6ea1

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

theorem _root_.solution (r : Fin 8) : taylorRowBox 0 0 0 13 r = tr0_0_0_13 r := by
  revert r; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
