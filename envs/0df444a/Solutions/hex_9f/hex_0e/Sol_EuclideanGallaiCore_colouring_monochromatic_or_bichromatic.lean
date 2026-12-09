-- Prove2me | solution 1 for EuclideanGallaiCore.colouring_monochromatic_or_bichromatic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:28:30.244318+00:00
-- url     : https://prove2.me/submissions/e7b0c8d5-57a5-4681-ac29-e586b53aafc3

import Definitions.hex_1d.hex_32.Def_EuclideanGallaiCore_8K0SN8

open EuclideanGallaiCore

theorem solution {I C : Type} (col : I → C) :
    ((∀ i j : I, col i = col j) ∨ (∃ i j : I, col i ≠ col j)) ∧
    ((∀ i j : I, col i = col j → i = j) → ∀ i j : I, i ≠ j → col i ≠ col j) := by
  constructor
  · by_cases h : ∀ i j : I, col i = col j
    · exact Or.inl h
    · right
      apply Classical.byContradiction
      intro hno
      apply h
      intro i j
      apply Classical.byContradiction
      intro hne
      exact hno ⟨i, j, hne⟩
  · intro hinj i j hij heq
    exact hij (hinj i j heq)
