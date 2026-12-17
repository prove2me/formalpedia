-- Prove2me | solution 1 for Young.Hybrid.tsum_zTerm_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:08:33.694638+00:00
-- url     : https://prove2.me/submissions/42115ddc-5734-455f-82d6-55978c39d95f

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_ce.hex_bb.Thm_Young_Hybrid_summable_norm_zTerm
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















theorem zCoef_prime_pow {c d p : ℕ} (hp : p.Prime) (e : ℕ) :
    zCoef c d (p ^ (e + 1)) = zLoc c d p := by
  rw [zCoef, ArithmeticFunction.prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
    Nat.primeFactors_prime_pow (Nat.succ_ne_zero e) hp, prod_singleton]







theorem natCast_pow_cpow (p e : ℕ) (s : ℂ) : ((p ^ e : ℕ) : ℂ) ^ s = ((p : ℂ) ^ s) ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, Nat.cast_mul, natCast_mul_natCast_cpow, ih, pow_succ]

theorem norm_cpow_neg_lt_one {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_natCast_cpow_of_pos hp.pos, neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)















/-! ### Holomorphy and the residue at `s = 1` -/











/-! ### The residue constant `P(1) = ζ(2)ζ(3)/ζ(6)` -/







/-! ### Bounds for the correction factors on `Re s ≥ ε` -/





/-! ### `ζ` on the strip `Re s > 0`: `ζ(s) = 1/(s-1) + 1 - s ∫_1^∞ {t} t^{-s-1} dt` -/

open MeasureTheory Set

























end Young.Hybrid



open Finset Complex Filter Topology
open Young
open Young.Hybrid

/-- The Euler factor of `Z_{c,d}` at `p`: `1 + g(p) x/(1 - x)` with `x = p^{-s}`. -/
theorem solution {c d p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    ∑' e, zTerm c d s (p ^ e) =
      1 + zLoc c d p * ((p : ℂ) ^ (-s) / (1 - (p : ℂ) ^ (-s))) := by
  set x := (p : ℂ) ^ (-s)
  have hx : ‖x‖ < 1 := norm_cpow_neg_lt_one hp (by linarith)
  have hsum : Summable fun e ↦ zTerm c d s (p ^ e) :=
    ((summable_norm_zTerm hs).comp_injective (Nat.pow_right_injective hp.two_le)).of_norm
  rw [hsum.tsum_eq_zero_add]
  have h0 : zTerm c d s (p ^ 0) = 1 := by simp [zTerm, zCoef]
  have h1 : ∀ e, zTerm c d s (p ^ (e + 1)) = zLoc c d p * x * x ^ e := fun e ↦ by
    rw [zTerm, zCoef_prime_pow hp, natCast_pow_cpow, pow_succ]; ring
  simp_rw [h0, h1]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hx]
  ring
