-- Prove2me | solution 1 for Young.Hybrid.integral_famSum
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:39:13.949344+00:00
-- url     : https://prove2.me/submissions/d4e27e2c-0871-434a-b7d7-0c1b7ef5a6fe

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Mathlib

/-!
# The hybrid large sieve for the family `χθ`

`∫_{−T}^{T} ∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} |∑_{n ≤ N} c_n χθ(n) n^{it}|² dt
   ≪ (1 + log T) (Q²kT + N) ∑ |c_n|²`

(`hybridLargeSieve`). The proof: the Gaussian form of Gallagher's lemma (`kernel_identity`) turns the
`t`-integral into an `x`-integral of sums `∑_n c_n χθ(n) e^{−a(x − log n)²}`; for each `x` the terms
with `|x − log n| ≤ h` lie in an interval of length `≪ hN` and get the large sieve for the family
(`largeSieve_family`) with that length, and the others are damped by `e^{−a h²}`.
-/

open Finset ElliottHalberstam MeasureTheory

namespace Young.Hybrid

/-! ### Sums over the family -/



variable {Q k : ℕ}













/-! ### The large sieve for coefficients supported in an interval -/



/-! ### The pointwise bound in `x` -/













/-! ### Integrating over `x` -/

















/-! ### The hybrid large sieve -/



end Young.Hybrid



open Finset ElliottHalberstam MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

theorem solution {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → α → ℝ}
    (hf : ∀ q χ θ, Integrable (f q χ θ) μ) :
    ∫ x, famSum Q k (fun q χ θ ↦ f q χ θ x) ∂μ = famSum Q k (fun q χ θ ↦ ∫ x, f q χ θ x ∂μ) := by
  unfold famSum
  rw [integral_finsetSum _ fun q _ ↦ ((integrable_finsetSum _ fun χ _ ↦
    integrable_finsetSum _ fun θ _ ↦ hf q χ θ).const_mul _)]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum _ fun χ _ ↦ integrable_finsetSum _ fun θ _ ↦ hf q χ θ]
  congr 1
  refine sum_congr rfl fun χ _ ↦ ?_
  rw [integral_finsetSum _ fun θ _ ↦ hf q χ θ]
