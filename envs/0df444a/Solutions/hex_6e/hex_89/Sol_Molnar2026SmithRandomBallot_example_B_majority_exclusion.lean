-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.example_B_majority_exclusion
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:15:22.53519+00:00
-- url     : https://prove2.me/submissions/529d8de9-af04-421e-a916-123fae0798b2

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib
open Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem solution :
    let R : Profile (Fin 4) 3 := ![[3, 0, 1, 2], [1, 2, 0, 3], [2, 0, 1, 3]]
    Beats R 0 1 ∧ Beats R 1 2 ∧ Beats R 2 0 ∧ Beats R 0 3 ∧ Beats R 1 3 ∧ Beats R 2 3 ∧
      (∀ x : Fin 4, ¬ IsCondorcetWinner R Finset.univ x) ∧
      (∀ e : Fin 4, e ≠ 3 → ∃ x, IsCondorcetWinner (restrict R (Finset.univ.erase e))
        (Finset.univ.erase e) x ∧ Beats R x 3) ∧
      randomBallot R Finset.univ 3 = 1/3 := by
  intros
  try simp only [IsFullSmith, IsCondorcetWinner]
  decide +kernel


