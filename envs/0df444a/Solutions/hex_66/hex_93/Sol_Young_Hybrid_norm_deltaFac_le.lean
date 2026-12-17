-- Prove2me | solution 1 for Young.Hybrid.norm_deltaFac_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:03:28.778041+00:00
-- url     : https://prove2.me/submissions/45a11a57-56b8-4d4b-aa5c-67ff20270174

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_c9.hex_5a.Thm_Young_Hybrid_norm_natCast_sub_one
import Theorems.hex_04.hex_09.Thm_Young_Hybrid_pow_card_primeFactors_le
import Theorems.hex_bb.hex_2a.Thm_Young_Hybrid_two_rpow_neg_lt_one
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



/-- On `Re s ≥ ε > 0` every local factor stays away from `0`: `|e_p(s)| ≥ 1 - 2^{-ε}`. -/
theorem one_sub_le_norm_eFac {p : ℕ} (hp : p.Prime) {s : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hs : ε ≤ s.re) : 1 - (2 : ℝ) ^ (-ε) ≤ ‖eFac p s‖ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hsub : ‖eFac p s - 1‖ ≤ (2 : ℝ) ^ (-ε) := by
    rw [norm_eFac_sub_one hp]
    calc (p : ℝ) ^ (-s.re) / ((p : ℝ) - 1) ≤ (p : ℝ) ^ (-s.re) :=
          div_le_self (by positivity) (by linarith)
      _ ≤ (p : ℝ) ^ (-ε) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (2 : ℝ) ^ (-ε) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
  have := norm_sub_norm_le (1 : ℂ) (1 - eFac p s)
  rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
  linarith





theorem norm_inv_eFac_le {p : ℕ} (hp : p.Prime) {s : ℂ} {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ s.re) :
    ‖(eFac p s)⁻¹‖ ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ (by linarith [two_rpow_neg_lt_one hε]) (one_sub_le_norm_eFac hp hε hs)





/-! ### The Euler product `P(s) = ∏_p e_p(s)` -/



















/-! ### The coefficients and the finite correction factors -/

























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

/-- **`|δ_d^{(c)}(s)| ≤ K d^ε`** on `Re s ≥ ε`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ c d : ℕ, d ≠ 0 → ∀ s : ℂ, ε ≤ s.re →
      ‖deltaFac c d s‖ ≤ K * (d : ℝ) ^ ε := by
  have h1 := two_rpow_neg_lt_one hε
  have h0 : 0 < (2 : ℝ) ^ (-ε) := by positivity
  have hB : 1 ≤ 2 * (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
    have : 1 ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ := by rw [one_le_inv₀ (by linarith)]; linarith
    linarith
  obtain ⟨K, hK, hKb⟩ := pow_card_primeFactors_le hB hε
  refine ⟨K, hK, fun c d hd s hs ↦ ?_⟩
  refine le_trans ?_ (hKb d hd)
  rw [deltaFac]
  refine (Finset.norm_prod_le _ _).trans ?_
  calc ∏ p ∈ d.primeFactors with ¬ p ∣ c, ‖(1 - (p : ℂ) ^ (-s)) * (eFac p s)⁻¹‖
      ≤ ∏ p ∈ d.primeFactors with ¬ p ∣ c, 2 * (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
        refine Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
        have hp' := Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
        rw [norm_mul]
        refine mul_le_mul ?_ (norm_inv_eFac_le hp' hε hs) (norm_nonneg _) (by norm_num)
        calc ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
          _ ≤ 2 := by
              rw [norm_one]; linarith [norm_cpow_neg_lt_one hp' (show 0 < s.re by linarith)]
    _ = (2 * (1 - (2 : ℝ) ^ (-ε))⁻¹) ^ (d.primeFactors.filter (¬ · ∣ c)).card := prod_const _
    _ ≤ (2 * (1 - (2 : ℝ) ^ (-ε))⁻¹) ^ d.primeFactors.card :=
        pow_le_pow_right₀ hB (card_le_card (filter_subset _ _))
