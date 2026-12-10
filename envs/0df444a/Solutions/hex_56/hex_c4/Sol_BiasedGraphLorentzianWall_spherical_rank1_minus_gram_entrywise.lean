-- Prove2me | solution 1 for BiasedGraphLorentzianWall.spherical_rank1_minus_gram_entrywise
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:00:36.311416+00:00
-- url     : https://prove2.me/submissions/c878934b-00db-493b-9371-c30557a33c19

theorem solution (lam Gij : Int) :
    (1 * 1 + 0 - 1 * 1 - 0 = 0) ∧
    (1 * 1 + 0 - 1 * (-1) - 0 = 2) ∧
    (1 * 2 + 0 - 0 - 0 = 2) ∧
    (2 * 2 + 4 * (lam - 1) - 0 - 4 * lam * 1 = 0) ∧
    (2 * 2 + 4 * (lam - 1) - 0 - 4 * lam * Gij = 2 * lam * (2 - 2 * Gij)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind
