-- Prove2me | solution 1 for Mendonca2026.binary_depth_three
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:53:27.818513+00:00
-- url     : https://prove2.me/submissions/ff6ea0f2-bd6f-4e78-ab53-3fb33a19e271

import Mathlib
import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
set_option autoImplicit false

set_option autoImplicit false

open Mendonca2026

namespace Mendonca2026

theorem binary_depth_three_arch :
    A 2 3 0 = 1 ∧ A 2 3 1 = 1 ∧ A 2 3 2 = 3 ∧ A 2 3 3 = 4 ∧ A 2 3 4 = 6 ∧ A 2 3 5 = 6 ∧
      A 2 3 6 = 10 ∧ A 2 3 7 = 11 := by
  decide

end Mendonca2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Mendonca2026 in
theorem solution :
    A 2 3 0 = 1 ∧ A 2 3 1 = 1 ∧ A 2 3 2 = 3 ∧ A 2 3 3 = 4 ∧ A 2 3 4 = 6 ∧ A 2 3 5 = 6 ∧
      A 2 3 6 = 10 ∧ A 2 3 7 = 11 := by
  apply Mendonca2026.binary_depth_three_arch <;> assumption
