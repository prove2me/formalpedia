-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.curvatureData01_1_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:20:05.858376+00:00
-- url     : https://prove2.me/submissions/d3308c29-ebb5-4cf9-8770-3602b1687a60

import Mathlib
import Definitions.hex_66.hex_bb.Def_OAIQ334E021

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
theorem _root_.solution (j : Fin 31) : curvatureBox 0 1 1 j=curvatureData01_1 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
