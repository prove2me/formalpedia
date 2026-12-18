-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tr0_0_1_2_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:01:12.374111+00:00
-- url     : https://prove2.me/submissions/33c9be4b-3343-40fa-8897-e17a418f509c

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023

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

theorem _root_.solution (r : Fin 8) : taylorRowBox 0 0 1 2 r = tr0_0_1_2 r := by
  revert r; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
