-- Prove2me | solution 1 for Han2026Stern.stern_values
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:14:59.320469+00:00
-- url     : https://prove2.me/submissions/066ad047-c46a-453c-be0e-3cd4ace18b13

import Mathlib
import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
set_option autoImplicit false

set_option autoImplicit false

open Han2026Stern Polynomial

namespace Han2026Stern

theorem stern_values_arch :
    (List.range 18).map stern = [0, 1, 1, 2, 1, 3, 2, 3, 1, 4, 3, 5, 2, 5, 3, 4, 1, 5] := by
  decide

end Han2026Stern

open Polynomial

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Han2026Stern in
theorem solution :
    (List.range 18).map stern = [0, 1, 1, 2, 1, 3, 2, 3, 1, 4, 3, 5, 2, 5, 3, 4, 1, 5] := by
  apply Han2026Stern.stern_values_arch <;> assumption
