-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.entry_7_1_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T09:40:59.524129+00:00
-- url     : https://prove2.me/submissions/3b1b708e-1968-4c6b-af6e-91414e4f9d1b

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramData_Block3Check7
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem entry_7_1_e_oai : Z 7 1 =
    ∑ k : Fin 27, lowerUnit entries k 7 * D k * lowerUnit entries k 1 := by
  decide +kernel

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.entry_7_1_e_oai := @OAI.MUB6.Certificate.GramData.Block3.entry_7_1_e_oai
