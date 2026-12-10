-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.example_5_6
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:15:29.591796+00:00
-- url     : https://prove2.me/submissions/408714f2-66d0-4d7b-8146-b63f6a6d5c7d

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib
open Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem solution :
    let R : Profile (Fin 4) 3 := ![[0, 1, 2, 3], [1, 3, 0, 2], [2, 3, 0, 1]]
    Beats R 0 1 ∧ Beats R 1 2 ∧ Beats R 2 3 ∧ Beats R 3 0 ∧ IsFullSmith R Finset.univ ∧
      srb R Finset.univ 0 = 1/3 ∧ srb R Finset.univ 1 = 1/3 ∧ srb R Finset.univ 2 = 1/3 ∧
      srb R Finset.univ 3 = 0 ∧
      IsCondorcetWinner (restrict R {0, 1, 2}) {0, 1, 2} 0 ∧
      srb (restrict R {0, 1, 2}) {0, 1, 2} 0 = 1 := by
  intros
  try simp only [IsFullSmith, IsCondorcetWinner]
  decide +kernel


