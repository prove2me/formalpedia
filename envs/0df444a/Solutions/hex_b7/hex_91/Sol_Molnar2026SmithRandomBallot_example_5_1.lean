-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.example_5_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:15:30.899627+00:00
-- url     : https://prove2.me/submissions/ee6cb1da-3574-41a0-8df6-c5455e220a0a

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib
open Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem solution :
    let R : Profile (Fin 4) 3 := ![[0, 1, 2, 3], [1, 2, 3, 0], [2, 3, 0, 1]]
    let R5 : Profile (Fin 4) 5 :=
      ![[0, 1, 2, 3], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 1, 2], [2, 1, 0, 3]]
    Beats R 0 1 ∧ Beats R 1 2 ∧ Beats R 2 3 ∧ Beats R 3 0 ∧ IsFullSmith R Finset.univ ∧
      srb R Finset.univ 3 = 0 ∧ (∀ x y : Fin 4, Beats R5 x y ↔ Beats R x y) ∧
      srb R5 Finset.univ 3 = 1/5 := by
  intros
  try simp only [IsFullSmith, IsCondorcetWinner]
  decide +kernel


