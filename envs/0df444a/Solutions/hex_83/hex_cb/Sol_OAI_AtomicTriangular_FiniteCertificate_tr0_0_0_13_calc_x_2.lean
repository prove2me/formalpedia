-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tr0_0_0_13_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:28:21.19856+00:00
-- url     : https://prove2.me/submissions/8ef5564f-0b6e-4d59-9583-91fcd2ad03d6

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

theorem _root_.solution (r : Fin 8) : taylorRowBox 0 0 0 13 r = tr0_0_0_13 r := by
  revert r; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
