-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tr0_1_0_13_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:04:05.485925+00:00
-- url     : https://prove2.me/submissions/7177de18-0037-406e-8d73-f6290c70dbb4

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

theorem _root_.solution (r : Fin 8) : taylorRowBox 0 1 0 13 r = tr0_1_0_13 r := by
  revert r; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
