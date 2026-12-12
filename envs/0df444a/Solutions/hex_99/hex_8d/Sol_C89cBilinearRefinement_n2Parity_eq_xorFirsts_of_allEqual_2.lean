-- Prove2me | solution 2 for C89cBilinearRefinement.n2Parity_eq_xorFirsts_of_allEqual
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:26:42.754575+00:00
-- url     : https://prove2.me/submissions/6c014de0-d063-4e25-98a8-c95dace2423b

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution :
    ∀ ps : List (Bool × Bool), allEqual ps = true → n2Parity ps = xorFirsts ps
  | [], _ => rfl
  | (a, b) :: rest, h => by
    simp only [allEqual, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hab, hrest⟩
    subst hab
    simp only [n2Parity, xorFirsts, Bool.and_self]
    rw [solution rest hrest]
