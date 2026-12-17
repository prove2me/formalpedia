-- Prove2me | solution 1 for Young.Hybrid.fam_eq_sum_famSet
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:56:48.064981+00:00
-- url     : https://prove2.me/submissions/a831f79e-b07c-4215-8551-888c3ee66a0f

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_b0.hex_fa.Def_Young_Hybrid_SideYoung
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# The side large sieve from Young's norm (Theorem 1.5, stage E2)

`sideSieve_of_dualBound`: the dual form of `Δ(R, ℓ, U, N) ≤ D` (`DualBound`) is a `SideSieve` for
the family `(q, χ, θ)` (`famSet`) with kernel `λ_{χθ, t - c₀}` and coefficients supported in
`c₀ + dyadic U`. `SideSieve.comp` moves a side sieve along an injective map of indices, and
`SideSieve.mono` passes to fewer dual points.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {ι ι' : Type*}





















end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι' : Type*}

theorem solution {M : Type*} [AddCommMonoid M] (Qs : Finset ℕ) (ℓ : ℕ)
    (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ ℓ → M) :
    fam Qs ℓ f = ∑ x ∈ famSet Qs ℓ, f x.1 x.2.1 x.2.2 := by
  classical
  unfold fam famSet
  rw [sum_sigma]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [sum_product]
