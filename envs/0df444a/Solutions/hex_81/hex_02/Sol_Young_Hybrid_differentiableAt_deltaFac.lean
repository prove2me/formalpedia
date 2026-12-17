-- Prove2me | solution 1 for Young.Hybrid.differentiableAt_deltaFac
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:07:43.473496+00:00
-- url     : https://prove2.me/submissions/dddcf401-3021-4111-a41e-4b00a0759e87

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_b8.hex_7e.Thm_Young_Hybrid_eFac_ne_zero
import Mathlib

/-!
# The Dirichlet series of Lemma 5.1 (blueprint, stage 4)

For `c, d ≥ 1` the blueprint's series is
`Z_{c,d}(s) = ∑_{m ∣ c^∞} ∑_{(n, cd) = 1} (n/φ(n)) (mn)^{-s}`.
Its coefficient at `n` depends only on the primes of `n`: a prime `p ∣ c` contributes `1`, a prime
`p ∣ d` with `p ∤ c` kills the term, and any other prime contributes `p/(p-1)`. So the coefficient
is `zCoef c d = ∏_{p ∣ n} g(p)`, a multiplicative function.

With `e_p(s) = 1 + p^{-s}/(p-1)` (this is the blueprint's `1 + p^{-1-s}/(1-p^{-1})`):

* `zSeries_hasSum`: for `Re s > 1`, `∑ zCoef c d n n^{-s} = ζ(s) P(s) ν_c(s) δ_d(s)`, where
  `P(s) = ∏_p e_p(s)`, `ν_c(s) = ∏_{p ∣ c} e_p(s)⁻¹` and
  `δ_d(s) = ∏_{p ∣ d, p ∤ c} (1 - p^{-s}) e_p(s)⁻¹`.
* `differentiableOn_eProd`: `P` is holomorphic on `Re s > 0`, so `zCont c d = ζ P ν_c δ_d` is
  holomorphic on `Re s > 0` except at `s = 1` (`differentiableAt_zCont`).
* `tendsto_zCont_residue`: `(s - 1) zCont c d s → P(1) ν_c(1) δ_d(1)` as `s → 1`.
* `eProd_one`: `P(1) = ∏_p (1 + 1/(p(p-1))) = ζ(2)ζ(3)/ζ(6)`.
* Bounds on `Re s ≥ ε`: `norm_eProd_le` (`|P(s)| ≤ C_ε`), `norm_nuFac_le` (`|ν_c(s)| ≤ C_ε c^ε`)
  and `norm_deltaFac_le` (`|δ_d(s)| ≤ C_ε d^ε`).
-/

open Finset Complex Filter Topology

namespace Young.Hybrid

/-! ### `B^{ω(n)} ≪_ε n^ε` -/



/-! ### The local factor `e_p(s)` -/

















theorem differentiable_natCast_cpow_neg {p : ℕ} (hp : p ≠ 0) :
    Differentiable ℂ fun s : ℂ ↦ (p : ℂ) ^ (-s) :=
  differentiable_neg.const_cpow (Or.inl (by exact_mod_cast hp))

theorem differentiable_eFac {p : ℕ} (hp : p ≠ 0) : Differentiable ℂ (eFac p) :=
  ((differentiable_natCast_cpow_neg hp).div_const _).const_add 1

/-! ### The Euler product `P(s) = ∏_p e_p(s)` -/



















/-! ### The coefficients and the finite correction factors -/









































/-! ### Holomorphy and the residue at `s = 1` -/











/-! ### The residue constant `P(1) = ζ(2)ζ(3)/ζ(6)` -/







/-! ### Bounds for the correction factors on `Re s ≥ ε` -/





/-! ### `ζ` on the strip `Re s > 0`: `ζ(s) = 1/(s-1) + 1 - s ∫_1^∞ {t} t^{-s-1} dt` -/

open MeasureTheory Set

























end Young.Hybrid



open Finset Complex Filter Topology
open Young
open Young.Hybrid

theorem solution (c d : ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (deltaFac c d) s := by
  unfold deltaFac
  have : (fun z ↦ ∏ p ∈ d.primeFactors with ¬ p ∣ c, (1 - (p : ℂ) ^ (-z)) * (eFac p z)⁻¹) =
      ∏ p ∈ d.primeFactors with ¬ p ∣ c, fun z ↦ (1 - (p : ℂ) ^ (-z)) * (eFac p z)⁻¹ := by
    ext z; simp [Finset.prod_apply]
  rw [this]
  refine DifferentiableAt.finsetProd fun p hp ↦ ?_
  have hp' := Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
  exact (((differentiable_natCast_cpow_neg hp'.ne_zero) s).const_sub 1).mul
    (((differentiable_eFac hp'.ne_zero) s).inv (eFac_ne_zero hp' hs))
