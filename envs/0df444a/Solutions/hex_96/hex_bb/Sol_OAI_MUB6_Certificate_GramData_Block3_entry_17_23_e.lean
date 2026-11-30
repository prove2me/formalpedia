-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.entry_17_23_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T09:06:12.621704+00:00
-- url     : https://prove2.me/submissions/84292884-6f67-43d1-b68e-76b5c29348d3

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramData_Block3Check20
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem entry_17_23_e_oai : Z 17 23 =
    ∑ k : Fin 27, lowerUnit entries k 17 * D k * lowerUnit entries k 23 := by
  decide +kernel

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.entry_17_23_e_oai := @OAI.MUB6.Certificate.GramData.Block3.entry_17_23_e_oai
