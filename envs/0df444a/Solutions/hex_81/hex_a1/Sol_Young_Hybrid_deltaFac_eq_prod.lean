-- Prove2me | solution 1 for Young.Hybrid.deltaFac_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:23:50.203739+00:00
-- url     : https://prove2.me/submissions/ac0b7ca5-a1ed-4338-b65d-45586b251aab

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Separating the `δ`-factor (blueprint, Prop. 5.3, shifted integral)

In the shifted integral of `S_{≤Y}` the pair `(x, y)` enters `Z_{c, kg}` through
`δ_{kg}^{(c)}(s)` with `g = x₁x₂y₁y₂`. This factor depends only on the primes of `kg`, which are
those of `a = k x₁x₂` together with those of `b = k y₁y₂`. Inclusion–exclusion on the common
primes separates it:
`δ_{kg} = δ_a δ_b Σ_{T ⊆ P(a) ∩ P(b)} ∏_{p ∈ T} (δ_p⁻¹ − 1)` (`deltaFac_sep`).
Each summand factors into an `x`-part times a `y`-part, since `T ⊆ P(a) ∩ P(b)` iff `T ⊆ P(a)`
and `T ⊆ P(b)`. This replaces the gcd parametrisation that the paper uses at this point.
-/

open Finset

namespace Young.Hybrid



















end Young.Hybrid



open Finset
open Young
open Young.Hybrid

theorem solution (c d : ℕ) (s : ℂ) :
    deltaFac c d s = ∏ p ∈ d.primeFactors, deltaLoc c s p := by
  classical
  rw [deltaFac, prod_filter]
  refine prod_congr rfl fun p _ ↦ ?_
  unfold deltaLoc
  split_ifs <;> rfl
