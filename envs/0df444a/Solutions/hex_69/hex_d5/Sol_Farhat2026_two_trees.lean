-- Prove2me | solution 1 for Farhat2026.two_trees
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:25:04.22993+00:00
-- url     : https://prove2.me/submissions/98cc29c9-c27c-49a0-861c-a9faed9bb1e6

import Mathlib
import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
set_option autoImplicit false

set_option autoImplicit false

open Finset

namespace Farhat2026

theorem two_trees_arch : ∀ S : Finset (Fin 2 × Fin 3),
    (S.filter (fun p => p.2 = 0)).card ≤ 1 → (S.filter (fun p => p.2 ≠ 0)).card ≤ 1 →
    ∃ t : Fin 2, ∃ l : Fin 3, l ≠ 0 ∧ (t, 0) ∉ S ∧ (t, l) ∉ S := by
  decide

end Farhat2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Farhat2026 in
theorem solution : ∀ S : Finset (Fin 2 × Fin 3),
    (S.filter (fun p => p.2 = 0)).card ≤ 1 → (S.filter (fun p => p.2 ≠ 0)).card ≤ 1 →
    ∃ t : Fin 2, ∃ l : Fin 3, l ≠ 0 ∧ (t, 0) ∉ S ∧ (t, l) ∉ S := by
  apply Farhat2026.two_trees_arch <;> assumption
