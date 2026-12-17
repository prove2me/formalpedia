-- Prove2me | solution 1 for Han2026Stern.shifted_table
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:15:17.09163+00:00
-- url     : https://prove2.me/submissions/059dda12-a0b0-47e2-94a1-b8543bc92f9b

import Mathlib
import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
set_option autoImplicit false

set_option autoImplicit false

open Han2026Stern Polynomial

namespace Han2026Stern

theorem shifted_table_arch :
    hankel (fun n => stern (n + 1)) 1 = 1 ∧ hankel (fun n => stern (n + 1)) 2 = 1 ∧
      hankel (fun n => stern (n + 1)) 3 = -2 ∧ hankel (fun n => stern (n + 1)) 4 = 0 ∧
      hankel (fun n => stern (n + 1)) 5 = 32 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

end Han2026Stern

open Polynomial

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Han2026Stern in
theorem solution :
    hankel (fun n => stern (n + 1)) 1 = 1 ∧ hankel (fun n => stern (n + 1)) 2 = 1 ∧
      hankel (fun n => stern (n + 1)) 3 = -2 ∧ hankel (fun n => stern (n + 1)) 4 = 0 ∧
      hankel (fun n => stern (n + 1)) 5 = 32 := by
  apply Han2026Stern.shifted_table_arch <;> assumption
