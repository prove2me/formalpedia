-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.entry_15_10_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T09:02:19.999834+00:00
-- url     : https://prove2.me/submissions/35adebcd-e34c-4fda-9cd9-0a6400fafc9b

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramData_Block3Check17
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem entry_15_10_e_oai : Z 15 10 =
    ∑ k : Fin 27, lowerUnit entries k 15 * D k * lowerUnit entries k 10 := by
  decide +kernel

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.entry_15_10_e_oai := @OAI.MUB6.Certificate.GramData.Block3.entry_15_10_e_oai
