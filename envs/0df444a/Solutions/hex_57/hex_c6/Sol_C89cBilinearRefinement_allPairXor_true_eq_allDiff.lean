-- Prove2me | solution 1 for C89cBilinearRefinement.allPairXor_true_eq_allDiff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:23:03.247035+00:00
-- url     : https://prove2.me/submissions/a58a6255-b0e3-4ba3-8ab9-3696b6b0efcd

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution :
    ∀ ps : List (Bool × Bool), allPairXor true ps = allDiff ps := by
  intro ps
  induction ps with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨a, b⟩ := p
    simp only [allPairXor, allDiff, ih]
    cases a <;> cases b <;> rfl
