-- Prove2me | solution 1 for Young.Hybrid.deltaFac_sep
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:07:39.833836+00:00
-- url     : https://prove2.me/submissions/b1bb672f-3992-413e-b15d-593d937c8b54

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_81.hex_a1.Thm_Young_Hybrid_deltaFac_eq_prod
import Theorems.hex_b8.hex_7e.Thm_Young_Hybrid_eFac_ne_zero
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

/-- `∏_{s ∪ t} f = (∏_s f)(∏_t f) Σ_{T ⊆ s ∩ t} ∏_T (f⁻¹ − 1)`. -/
theorem prod_union_eq_sum {s t : Finset ℕ} {f : ℕ → ℂ} (hf : ∀ p ∈ s ∩ t, f p ≠ 0) :
    ∏ p ∈ s ∪ t, f p =
      (∏ p ∈ s, f p) * (∏ p ∈ t, f p) * ∑ T ∈ (s ∩ t).powerset, ∏ p ∈ T, ((f p)⁻¹ - 1) := by
  have h1 : ∑ T ∈ (s ∩ t).powerset, ∏ p ∈ T, ((f p)⁻¹ - 1) = ∏ p ∈ s ∩ t, (f p)⁻¹ := by
    rw [← prod_one_add]
    exact prod_congr rfl fun p _ ↦ by ring
  have h2 : ∏ p ∈ s ∩ t, f p ≠ 0 := prod_ne_zero_iff.2 hf
  rw [h1, prod_inv_distrib, ← prod_union_inter (s₁ := s) (s₂ := t)]
  field_simp





theorem deltaLoc_ne_zero {c p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    deltaLoc c s p ≠ 0 := by
  unfold deltaLoc
  split_ifs
  · exact one_ne_zero
  · refine mul_ne_zero ?_ (inv_ne_zero (eFac_ne_zero hp hs))
    intro h
    have h1 : (p : ℂ) ^ (-s) = 1 := by linear_combination -h
    have h2 := congrArg norm h1
    rw [norm_one, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos
      (by exact_mod_cast hp.pos)] at h2
    have : (p : ℝ) ^ (-s).re < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by simp [hs])
    linarith

theorem primeFactors_kg {k a b c d : ℕ} (hk : k ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) :
    (k * (a * b * c * d)).primeFactors =
      (k * a * b).primeFactors ∪ (k * c * d).primeFactors := by
  simp only [Nat.primeFactors_mul, hk, ha, hb, hc, hd, ne_eq, mul_eq_zero, or_self,
    not_false_eq_true]
  ext p
  simp only [mem_union]
  tauto









end Young.Hybrid



open Finset
open Young
open Young.Hybrid

/-- **The `δ`-factor separated.** For `Re s > 0` and nonzero `k, x₁, x₂, y₁, y₂`, with
`a = k x₁ x₂`, `b = k y₁ y₂`:
`δ_{k x₁x₂y₁y₂}^{(c)}(s) = δ_a δ_b Σ_{T ⊆ P(a) ∩ P(b)} ∏_{p ∈ T} (δ_p(s)⁻¹ − 1)`. -/
theorem solution {c k x₁ x₂ y₁ y₂ : ℕ} {s : ℂ} (hs : 0 < s.re) (hk : k ≠ 0) (hx₁ : x₁ ≠ 0)
    (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    deltaFac c (k * (x₁ * x₂ * y₁ * y₂)) s =
      deltaFac c (k * x₁ * x₂) s * deltaFac c (k * y₁ * y₂) s *
        ∑ T ∈ ((k * x₁ * x₂).primeFactors ∩ (k * y₁ * y₂).primeFactors).powerset,
          ∏ p ∈ T, ((deltaLoc c s p)⁻¹ - 1) := by
  rw [deltaFac_eq_prod, deltaFac_eq_prod, deltaFac_eq_prod,
    primeFactors_kg hk hx₁ hx₂ hy₁ hy₂]
  exact prod_union_eq_sum fun p hp ↦
    deltaLoc_ne_zero (Nat.prime_of_mem_primeFactors (mem_inter.1 hp).1) hs
