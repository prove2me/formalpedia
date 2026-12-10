-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.example_C_4
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:15:28.233274+00:00
-- url     : https://prove2.me/submissions/6bc12823-bdcd-4cdc-b4d4-45257961f05d

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib
open Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem solution :
    let R : Profile (Fin 4) 3 := ![[0, 1, 2, 3], [2, 1, 3, 0], [3, 0, 1, 2]]
    IsFullSmith R Finset.univ ∧ srb R Finset.univ 0 = 1/3 ∧ srb R Finset.univ 1 = 0 ∧
      srb R Finset.univ 2 = 1/3 ∧ srb R Finset.univ 3 = 1/3 ∧
      support R 1 2 = 2 ∧ support R 2 1 = 1 := by
  intros
  try simp only [IsFullSmith, IsCondorcetWinner]
  decide +kernel


