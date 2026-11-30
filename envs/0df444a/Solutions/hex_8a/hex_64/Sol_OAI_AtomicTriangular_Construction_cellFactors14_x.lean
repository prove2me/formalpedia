-- Prove2me | solution 1 for OAI.AtomicTriangular.Construction.cellFactors14_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T04:10:38.249203+00:00
-- url     : https://prove2.me/submissions/6b012068-6c85-4c80-b23b-e9bd36b3b6c3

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
lemma cellFactors14_x_oai (k : Fin 100) :
    (∀ j : Fin 15, 0 ≤ cellFactor 14 k j) ∧ cellBarrier 14 < ∏ j : Fin 15,(cellFactor 14 k j)^2 := by
  exact (show ∀ k : Fin 100,
    (∀ j : Fin 15, 0 ≤ cellFactor 14 k j) ∧ cellBarrier 14 < ∏ j : Fin 15,(cellFactor 14 k j)^2 by decide +kernel) k
end AtomicTriangular.Construction
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.Construction.cellFactors14_x_oai := @OAI.AtomicTriangular.Construction.cellFactors14_x_oai
