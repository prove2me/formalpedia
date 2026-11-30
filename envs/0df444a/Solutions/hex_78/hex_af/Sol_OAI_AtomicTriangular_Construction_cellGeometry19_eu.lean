-- Prove2me | solution 1 for OAI.AtomicTriangular.Construction.cellGeometry19_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T13:11:15.541823+00:00
-- url     : https://prove2.me/submissions/dcfc0246-6e50-4497-b6f3-a9da2426114d

import Mathlib
import Definitions.hex_37.hex_15.Def_OAIQ334E011

section
-- module Solutions.OAIQ334_EU.Triangular_Signs_SineGrid1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.Construction
lemma cellGeometry19_eu_oai (k : Fin 100) :
    0 ≤ cellMagnitude 19 k ∧ cellMagnitude 19 k≤3 ∧
    (∀ j : Fin 15,j≠localPivot 19 → 0 ≤ cellSeparation 19 k j ∧ cellSeparation 19 k j≤18) := by
  exact (show ∀ k : Fin 100,
    0 ≤ cellMagnitude 19 k ∧ cellMagnitude 19 k≤3 ∧
    (∀ j : Fin 15,j≠localPivot 19 → 0 ≤ cellSeparation 19 k j ∧ cellSeparation 19 k j≤18) by decide +kernel) k
end AtomicTriangular.Construction
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.Construction.cellGeometry19_eu_oai := @OAI.AtomicTriangular.Construction.cellGeometry19_eu_oai
