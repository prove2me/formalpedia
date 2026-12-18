-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tr0_0_0_4_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:53:09.144394+00:00
-- url     : https://prove2.me/submissions/d8fdee9f-2053-4bc4-a8b4-25cd88b8c49a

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

theorem _root_.solution (r : Fin 8) : taylorRowBox 0 0 0 4 r = tr0_0_0_4 r := by
  revert r; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
