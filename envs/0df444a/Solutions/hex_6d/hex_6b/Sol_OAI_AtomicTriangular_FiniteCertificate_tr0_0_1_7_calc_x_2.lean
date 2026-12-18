-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tr0_0_1_7_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:03:32.177689+00:00
-- url     : https://prove2.me/submissions/72bdd39b-0f1a-4b0d-84e9-e3fa15dd8ca3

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

theorem _root_.solution (r : Fin 8) : taylorRowBox 0 0 1 7 r = tr0_0_1_7 r := by
  revert r; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
