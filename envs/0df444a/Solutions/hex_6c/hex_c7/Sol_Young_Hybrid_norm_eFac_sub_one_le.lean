-- Prove2me | solution 1 for Young.Hybrid.norm_eFac_sub_one_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:01:45.4453+00:00
-- url     : https://prove2.me/submissions/f11ac5a6-81a5-4a11-9563-e553256b5abf

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_c9.hex_5a.Thm_Young_Hybrid_norm_natCast_sub_one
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





theorem norm_eFac_sub_one {p : ℕ} (hp : p.Prime) (s : ℂ) :
    ‖eFac p s - 1‖ = (p : ℝ) ^ (-s.re) / ((p : ℝ) - 1) := by
  rw [eFac, add_sub_cancel_left, norm_div, norm_natCast_sub_one hp,
    norm_natCast_cpow_of_pos hp.pos, neg_re]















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

theorem solution {p : ℕ} (hp : p.Prime) {s : ℂ} {ε : ℝ} (hs : ε ≤ s.re) :
    ‖eFac p s - 1‖ ≤ 2 * (p : ℝ) ^ (-1 - ε) := by
  rw [norm_eFac_sub_one hp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  rw [div_le_iff₀ (by linarith)]
  have h1 : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : (p : ℝ) ^ (-1 - ε) * p = (p : ℝ) ^ (-ε) := by
    rw [show -1 - ε = -ε - 1 by ring, Real.rpow_sub_one hp0.ne', div_mul_cancel₀ _ hp0.ne']
  have h3 : 0 ≤ (p : ℝ) ^ (-1 - ε) := by positivity
  nlinarith
