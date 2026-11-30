-- Prove2me | solution 1 for LefebvreVariations.conformal_pvalue_correlation_two_calibration
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T23:56:09.530067+00:00
-- url     : https://prove2.me/submissions/fea47618-3d60-4780-917b-d79167fa2683

import Mathlib

theorem solution :
    let p : Equiv.Perm (Fin 4) → Fin 2 → ℚ := fun σ j =>
      (1 + (((Finset.univ : Finset (Fin 2)).filter
        fun i => σ (Fin.natAdd 2 j) ≤ σ (Fin.castAdd 2 i)).card : ℚ)) / 3
    let E : (Equiv.Perm (Fin 4) → ℚ) → ℚ := fun f => (∑ σ, f σ) / 24
    (E (fun σ => p σ 0 ^ 2) - E (fun σ => p σ 0) ^ 2 = 2 / 27) ∧
    (E (fun σ => p σ 1 ^ 2) - E (fun σ => p σ 1) ^ 2 = 2 / 27) ∧
    (E (fun σ => p σ 0 * p σ 1) - E (fun σ => p σ 0) * E (fun σ => p σ 1) = 1 / 54) := by
  decide +kernel
