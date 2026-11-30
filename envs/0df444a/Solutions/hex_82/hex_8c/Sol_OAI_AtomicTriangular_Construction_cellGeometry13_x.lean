-- Prove2me | solution 1 for OAI.AtomicTriangular.Construction.cellGeometry13_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T04:14:22.573213+00:00
-- url     : https://prove2.me/submissions/082e3e76-4b0b-4c4c-88e2-19f6cd23d14a

import Mathlib
import Definitions.hex_5e.hex_2d.Def_OAIQ257X011

section
-- module Solutions.OAIQ250_TR.Triangular_Signs_SineGrid1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.Construction
lemma cellGeometry13_x_oai (k : Fin 100) :
    0 ≤ cellMagnitude 13 k ∧ cellMagnitude 13 k≤3 ∧
    (∀ j : Fin 15,j≠localPivot 13 → 0 ≤ cellSeparation 13 k j ∧ cellSeparation 13 k j≤18) := by
  exact (show ∀ k : Fin 100,
    0 ≤ cellMagnitude 13 k ∧ cellMagnitude 13 k≤3 ∧
    (∀ j : Fin 15,j≠localPivot 13 → 0 ≤ cellSeparation 13 k j ∧ cellSeparation 13 k j≤18) by decide +kernel) k
end AtomicTriangular.Construction
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.Construction.cellGeometry13_x_oai := @OAI.AtomicTriangular.Construction.cellGeometry13_x_oai
