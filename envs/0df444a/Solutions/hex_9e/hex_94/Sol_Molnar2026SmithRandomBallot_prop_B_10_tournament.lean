-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.prop_B_10_tournament
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:15:19.607939+00:00
-- url     : https://prove2.me/submissions/928e7b76-b431-4af0-8101-6477465bf0dc

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib
open Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem solution :
    let R : Profile (Fin 10) 3 := ![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2],
      [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]]
    IsFullSmith R Finset.univ ∧ (∀ x : Fin 10, x ≠ 0 → (Beats R x 0 ↔ x ≠ 6 ∧ x ≠ 9)) ∧
      Beats R 6 1 ∧ Beats R 9 1 ∧ Beats R 1 0 := by
  intros
  try simp only [IsFullSmith, IsCondorcetWinner]
  decide +kernel


