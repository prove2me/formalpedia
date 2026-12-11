-- Prove2me | solution 1 for GlobalTheory.EigTransport.sum_single
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:28:31.335498+00:00
-- url     : https://prove2.me/submissions/4b1b3fa8-d510-4dfa-9eda-15320e8614fe

import Mathlib
theorem solution {M : Type} [AddCommGroup M] [Module ℂ M] (d : List ℤ) (G : List ℤ → M) :
    ∑ d' ∈ (Finsupp.single d (1 : ℂ)).support, (Finsupp.single d (1 : ℂ)) d' • G d' = G d := by
  rw [Finsupp.support_single_ne_zero _ one_ne_zero]
  simp
