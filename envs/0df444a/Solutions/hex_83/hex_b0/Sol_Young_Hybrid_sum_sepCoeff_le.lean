-- Prove2me | solution 1 for Young.Hybrid.sum_sepCoeff_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:15:10.097535+00:00
-- url     : https://prove2.me/submissions/41a270aa-bda8-4b83-a0c6-a57a7d2d73a7

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_66.hex_93.Thm_Young_Hybrid_norm_deltaFac_le
import Theorems.hex_b8.hex_2e.Thm_Young_Hybrid_sum_powerset_norm_le
import Mathlib

/-!
# The separated shifted integrand (blueprint, Prop. 5.3)

In the shifted integral of `S_{≤Y}` the pair `(x, y)` carries
`1[(c, kg) = 1] α_x χ(x₁)\bar χ(x₂) \bar{α_y χ(y₁)\bar χ(y₂)} δ_{kg}^{(c)}(s)`, `g = x₁x₂y₁y₂`.

* `charPart_delta_eq`: this is `1[(c, k) = 1] Σ_{S} ∏_{p ∈ S} f_p(s) · A^S_x χ \bar{A'^S_y χ}`,
  with `S` running over the subsets of a fixed finite set of primes (`primeBox k N`),
  `A^S_x = 1[S ⊆ P(kx₁x₂)] α_x δ_{kx₁x₂}(s)` (`sepCoeff`) and `A'^S` the same with `\bar δ`.
  The coprimality `(c, g) = 1` is automatic, since otherwise a character value vanishes, and on
  it `δ^{(c)} = δ^{(1)}`.
* `sum_sepCoeff_le`: `Σ_S |∏_S f_p| Σ_x |A^S_x|² ≪ (kN)^{3ε} Σ |α|²` on `Re s ≥ ε`, and the
  same for `A'^S`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid









theorem primeFactors_subset_primeBox {k : ℕ} (hk : k ≠ 0) {N : ℝ} {u : ℕ × ℕ}
    (hu : u ∈ pairs N) : (k * u.1 * u.2).primeFactors ⊆ primeBox k N := by
  obtain ⟨h1, h2, h3⟩ := mem_pairs hu
  have hle : u.1 * u.2 ≤ ⌊N⌋₊ := Nat.le_floor (by push_cast; exact h3)
  refine Nat.primeFactors_mono ?_ (mul_ne_zero hk (Nat.factorial_ne_zero _))
  rw [mul_assoc]
  exact mul_dvd_mul_left k (Nat.dvd_factorial (by positivity) hle)

















end Young.Hybrid



open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The separated coefficients are small on average**:
`Σ_S |∏_S f_p(s)| Σ_x |A^S_x|² ≤ K (kN)^{3ε} Σ |α|²` on `Re s ≥ ε`, for `A^S = sepCoeff` and
`A'^S = sepCoeff'`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (α : ℕ × ℕ → ℂ) (k : ℕ), k ≠ 0 → ∀ N : ℝ, ∀ s : ℂ, ε ≤ s.re →
      ∑ S ∈ (primeBox k N).powerset, ‖∏ p ∈ S, sepF s p‖ *
          ∑ u ∈ pairs N, (‖sepCoeff α k S s u‖ ^ 2 + ‖sepCoeff' α k S s u‖ ^ 2) ≤
        K * ((k : ℝ) * N) ^ (3 * ε) * ∑ u ∈ pairs N, ‖α u‖ ^ 2 := by
  obtain ⟨K₁, hK₁, h₁⟩ := norm_deltaFac_le hε
  obtain ⟨K₂, hK₂, h₂⟩ := sum_powerset_norm_le hε
  refine ⟨2 * K₁ ^ 2 * K₂, by positivity, fun α k hk N s hs ↦ ?_⟩
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun u hu ↦ ?_
  obtain ⟨hu1, hu2, hu3⟩ := mem_pairs hu
  set a := k * u.1 * u.2 with ha
  have ha0 : a ≠ 0 := by positivity
  have hδ := h₁ 1 a ha0 s hs
  have hpt : ∀ S ∈ (primeBox k N).powerset,
      ‖∏ p ∈ S, sepF s p‖ * (‖sepCoeff α k S s u‖ ^ 2 + ‖sepCoeff' α k S s u‖ ^ 2) ≤
        (if S ⊆ a.primeFactors then ‖∏ p ∈ S, sepF s p‖ else 0) *
          (2 * (K₁ * (a : ℝ) ^ ε) ^ 2 * ‖α u‖ ^ 2) := by
    intro S _
    unfold sepCoeff sepCoeff'
    by_cases hS : S ⊆ a.primeFactors
    · rw [← ha, if_pos hS, if_pos hS, if_pos hS, norm_mul, norm_mul, Complex.norm_conj]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h0 : 0 ≤ ‖deltaFac 1 a s‖ := norm_nonneg _
      have : ‖deltaFac 1 a s‖ ^ 2 ≤ (K₁ * (a : ℝ) ^ ε) ^ 2 := pow_le_pow_left₀ h0 hδ 2
      nlinarith [sq_nonneg ‖α u‖]
    · rw [← ha, if_neg hS, if_neg hS, if_neg hS]; simp
  refine (sum_le_sum hpt).trans ?_
  rw [← sum_mul]
  have hsum := h₂ (primeBox k N) a ha0 (primeFactors_subset_primeBox hk hu) s hs
  have hak : (a : ℝ) ≤ k * N := by
    rw [ha]; push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hu3 (Nat.cast_nonneg _)
  have hapos : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hpow : (a : ℝ) ^ ε ≤ ((k : ℝ) * N) ^ ε := Real.rpow_le_rpow hapos hak hε.le
  have hpow3 : ((k : ℝ) * N) ^ (3 * ε) = (((k : ℝ) * N) ^ ε) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hapos.trans hak)]; ring_nf
  have hX : 0 ≤ (a : ℝ) ^ ε := by positivity
  rw [hpow3]
  have hS0 : 0 ≤ ∑ S ∈ (primeBox k N).powerset,
      (if S ⊆ a.primeFactors then ‖∏ p ∈ S, sepF s p‖ else 0) :=
    sum_nonneg fun S _ ↦ by split_ifs <;> positivity
  calc (∑ S ∈ (primeBox k N).powerset, if S ⊆ a.primeFactors then ‖∏ p ∈ S, sepF s p‖ else 0) *
        (2 * (K₁ * (a : ℝ) ^ ε) ^ 2 * ‖α u‖ ^ 2)
      ≤ (K₂ * (a : ℝ) ^ ε) * (2 * (K₁ * (a : ℝ) ^ ε) ^ 2 * ‖α u‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = 2 * K₁ ^ 2 * K₂ * ((a : ℝ) ^ ε) ^ 3 * ‖α u‖ ^ 2 := by ring
    _ ≤ 2 * K₁ ^ 2 * K₂ * (((k : ℝ) * N) ^ ε) ^ 3 * ‖α u‖ ^ 2 := by
        gcongr
    _ = _ := by ring
