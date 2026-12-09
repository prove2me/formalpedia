-- Prove2me | solution 1 for GlobalTheory.HeckeSup.valuation_natCast_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:11:41.572755+00:00
-- url     : https://prove2.me/submissions/12792656-be77-4c68-b181-727fc3b32848

import Mathlib
open IsDedekindDomain NumberField
theorem solution {K : Type} [Field K] [NumberField K] {la : HeightOneSpectrum (𝓞 K)} {p : ℕ}
    (hp : (p : 𝓞 K) ∉ la.asIdeal) (f : ℕ) : la.valuation K ((p ^ f : ℕ) : K) = 1 := by
  have h1 : la.valuation K ((p : 𝓞 K) : K) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.mpr hp
  have : ((p ^ f : ℕ) : K) = ((p : 𝓞 K) : K) ^ f := by push_cast; rfl
  rw [this, map_pow, h1, one_pow]
