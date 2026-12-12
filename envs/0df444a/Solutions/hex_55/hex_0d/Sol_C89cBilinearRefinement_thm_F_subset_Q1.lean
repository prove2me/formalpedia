-- Prove2me | solution 1 for C89cBilinearRefinement.thm_F_subset_Q1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:27:33.901357+00:00
-- url     : https://prove2.me/submissions/c8c92c71-b0e0-4f23-b1ca-be5782baf5ce

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG
import Theorems.hex_e9.hex_90.Thm_C89cBilinearRefinement_n2Parity_eq_false_of_allDiff

open C89cBilinearRefinement

theorem solution (ps : List (Bool × Bool)) (zm2 zm1 : Bool)
    (hF : inF ps zm2 zm1 = true) : Q_ell ps zm2 zm1 = true := by
  simp only [inF, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hF
  rcases hF with ⟨⟨h1, _⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · simp [Q_ell, h1, h3]
  · have hn2 := n2Parity_eq_false_of_allDiff ps h3
    simp [Q_ell, h1, h2, hn2]
