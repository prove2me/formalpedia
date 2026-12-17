-- Prove2me | solution 1 for Young.Hybrid.norm_tprod_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:57:49.075492+00:00
-- url     : https://prove2.me/submissions/9cc35843-26b0-4558-824e-d9ae4e070437

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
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

/-- `‖∏ (1 + f i)‖ ≤ exp (∑ ‖f i‖)` for an infinite product. -/
theorem solution {ι : Type*} {f : ι → ℂ} {P : ℂ} (hP : HasProd (fun i ↦ 1 + f i) P)
    (hf : Summable fun i ↦ ‖f i‖) : ‖P‖ ≤ Real.exp (∑' i, ‖f i‖) := by
  have hfin : ∀ S : Finset ι, ‖∏ i ∈ S, (1 + f i)‖ ≤ Real.exp (∑' i, ‖f i‖) := fun S ↦ by
    calc ‖∏ i ∈ S, (1 + f i)‖ ≤ ∏ i ∈ S, ‖1 + f i‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ i ∈ S, Real.exp ‖f i‖ := by
          refine Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
          calc ‖1 + f i‖ ≤ ‖(1 : ℂ)‖ + ‖f i‖ := norm_add_le _ _
            _ = ‖f i‖ + 1 := by rw [norm_one, add_comm]
            _ ≤ Real.exp ‖f i‖ := Real.add_one_le_exp _
      _ = Real.exp (∑ i ∈ S, ‖f i‖) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' i, ‖f i‖) :=
          Real.exp_le_exp.2 (hf.sum_le_tsum S fun _ _ ↦ norm_nonneg _)
  exact le_of_tendsto' (continuous_norm.tendsto P |>.comp hP) hfin
