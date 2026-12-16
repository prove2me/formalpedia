-- Prove2me | solution 1 for Gabric2026.example_word
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:25:33.575596+00:00
-- url     : https://prove2.me/submissions/d8e9097e-23fc-439d-a1af-ede9c1810c7a

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Gabric2026

theorem example_word_arch :
    IsRich ([0, 1, 2, 1, 1, 2, 1, 1] : List (Fin 3)) ∧
    Ipos ([0, 1, 2, 1, 1, 2, 1, 1] : List (Fin 3)) 1 = {2, 3} ∧
    Ipos ([0, 1, 2, 1, 1, 2, 1, 1] : List (Fin 3)) 2 = {5} := by
  decide


end Gabric2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Gabric2026 in
theorem solution :
    IsRich ([0, 1, 2, 1, 1, 2, 1, 1] : List (Fin 3)) ∧
    Ipos ([0, 1, 2, 1, 1, 2, 1, 1] : List (Fin 3)) 1 = {2, 3} ∧
    Ipos ([0, 1, 2, 1, 1, 2, 1, 1] : List (Fin 3)) 2 = {5} := by
  apply Gabric2026.example_word_arch <;> assumption
