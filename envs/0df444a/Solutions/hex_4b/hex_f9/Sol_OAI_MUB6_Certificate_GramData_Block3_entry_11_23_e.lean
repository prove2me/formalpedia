-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.entry_11_23_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-07T20:37:28.811276+00:00
-- url     : https://prove2.me/submissions/0b1b787f-39f4-420b-a552-868ac9dc3b7c

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramData_Block3Check13
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem entry_11_23_e_oai : Z 11 23 =
    ∑ k : Fin 27, lowerUnit entries k 11 * D k * lowerUnit entries k 23 := by
  decide +kernel

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.entry_11_23_e_oai := @OAI.MUB6.Certificate.GramData.Block3.entry_11_23_e_oai
