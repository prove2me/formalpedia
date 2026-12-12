-- Prove2me | solution 2 for C89cBilinearRefinement.allPairXor_true_eq_allDiff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:27:22.66148+00:00
-- url     : https://prove2.me/submissions/2805042e-d56b-4c84-a3bc-e352d28e10db

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution :
    ∀ ps : List (Bool × Bool), allPairXor true ps = allDiff ps
  | [] => rfl
  | (a, b) :: rest => by
    have h1 : (xor a b == true) = (a != b) := by cases a <;> cases b <;> rfl
    simp only [allPairXor, allDiff, h1, solution rest]
