-- Prove2me | solution 1 for Young.Hybrid.tendsto_zCont_residue
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:14:19.07082+00:00
-- url     : https://prove2.me/submissions/bc70fc25-4fea-41f7-8fac-104cabcb4952

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_81.hex_02.Thm_Young_Hybrid_differentiableAt_deltaFac
import Theorems.hex_3a.hex_0e.Thm_Young_Hybrid_differentiableAt_nuFac
import Theorems.hex_3c.hex_8f.Thm_Young_Hybrid_differentiableOn_eProd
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





theorem differentiableAt_eProd {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ eProd s :=
  differentiableOn_eProd.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)





/-! ### The residue constant `P(1) = ζ(2)ζ(3)/ζ(6)` -/







/-! ### Bounds for the correction factors on `Re s ≥ ε` -/





/-! ### `ζ` on the strip `Re s > 0`: `ζ(s) = 1/(s-1) + 1 - s ∫_1^∞ {t} t^{-s-1} dt` -/

open MeasureTheory Set

























end Young.Hybrid



open Finset Complex Filter Topology
open Young
open Young.Hybrid

/-- **The residue at `s = 1`**: `(s - 1) zCont c d s → P(1) ν_c(1) δ_d(1)`. -/
theorem solution (c d : ℕ) :
    Tendsto (fun s ↦ (s - 1) * zCont c d s) (𝓝[≠] 1)
      (𝓝 (eProd 1 * nuFac c 1 * deltaFac c d 1)) := by
  have h1 : (0 : ℝ) < (1 : ℂ).re := by simp
  have hc : ContinuousAt (fun s ↦ eProd s * nuFac c s * deltaFac c d s) 1 :=
    (((differentiableAt_eProd h1).mul (differentiableAt_nuFac c h1)).mul
      (differentiableAt_deltaFac c d h1)).continuousAt
  have := riemannZeta_residue_one.mul (hc.tendsto.mono_left nhdsWithin_le_nhds)
  rw [one_mul] at this
  refine this.congr fun s ↦ ?_
  simp only [zCont]
  ring
