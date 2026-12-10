-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.example_4_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:15:32.197125+00:00
-- url     : https://prove2.me/submissions/4b0d37e5-24bc-44c3-bf0a-898e6a6adbb1

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib
open Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem solution :
    let R : Profile (Fin 4) 5 := ![[0, 1, 2, 3], [1, 3, 2, 0], [2, 0, 3, 1], [3, 1, 2, 0], [2, 0, 1, 3]]
    Beats R 0 1 ∧ Beats R 1 2 ∧ Beats R 2 0 ∧
      (∀ x : Fin 4, x ≠ 3 → support R x 3 = 3 ∧ support R 3 x = 2) ∧
      smith R Finset.univ = {0, 1, 2} ∧
      randomBallot R Finset.univ 0 = 1/5 ∧ randomBallot R Finset.univ 1 = 1/5 ∧
      randomBallot R Finset.univ 2 = 2/5 ∧ randomBallot R Finset.univ 3 = 1/5 ∧
      srb R Finset.univ 0 = 1/5 ∧ srb R Finset.univ 1 = 2/5 ∧ srb R Finset.univ 2 = 2/5 ∧
      srb R Finset.univ 3 = 0 := by
  intros
  try simp only [IsFullSmith, IsCondorcetWinner]
  decide +kernel


