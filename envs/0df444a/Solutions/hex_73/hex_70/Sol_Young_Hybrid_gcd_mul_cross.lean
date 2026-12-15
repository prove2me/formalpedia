-- Prove2me | solution 1 for Young.Hybrid.gcd_mul_cross
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:39:11.594161+00:00
-- url     : https://prove2.me/submissions/d0f5a4b5-2189-41a0-bb59-079bfc92750d

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# The gcd structure and the key Möbius identity (blueprint, Sections S_∞ and main term)

Two elementary facts behind the blueprint of Young's Sections 5.4–5.5.

* `gcd_mul_cross` (**Lemma A**): if `(a₁, b₁) = (a₂, b₂) = 1` then
  `gcd(a₁b₂, a₂b₁) = (a₁, a₂)(b₁, b₂)`. This is what makes the cross terms
  `m₁ = a₁b₂/(g₁g₂)`, `m₂ = a₂b₁/(g₁g₂)` coprime.
* `sum_moebius_smooth_eq` (**the key identity**): for `g, D ≠ 0` and any `G`,
  `∑_{d ∣ g} μ(d) ∑_{r ∣ D, r ∣ g^∞, dr ∣ D} G(dr) = G(1)`.
  It replaces Young's four-way split (5.39) in the main-term cancellation: the per-pair weight of
  `S⁽⁰⁾_{∞,1}` minus that of `S⁽⁰⁾_{≤Y}` becomes a single error sum.

Here `r ∣ g^∞` is expressed as `r.primeFactors ⊆ g.primeFactors`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Young.Hybrid











end Young.Hybrid



open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open Young
open Young.Hybrid

/-- **Lemma A.** For coprime pairs `(a₁, b₁)` and `(a₂, b₂)`,
`gcd(a₁b₂, a₂b₁) = gcd(a₁, a₂) · gcd(b₁, b₂)`. -/
theorem solution {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hb₂ : b₂ ≠ 0) (h₁ : a₁.Coprime b₁) (h₂ : a₂.Coprime b₂) :
    Nat.gcd (a₁ * b₂) (a₂ * b₁) = Nat.gcd a₁ a₂ * Nat.gcd b₁ b₂ := by
  have hx : a₁ * b₂ ≠ 0 := mul_ne_zero ha₁ hb₂
  have hy : a₂ * b₁ ≠ 0 := mul_ne_zero ha₂ hb₁
  have hga : Nat.gcd a₁ a₂ ≠ 0 := Nat.gcd_ne_zero_left ha₁
  have hgb : Nat.gcd b₁ b₂ ≠ 0 := Nat.gcd_ne_zero_left hb₁
  refine Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left hx) (mul_ne_zero hga hgb) fun p ↦ ?_
  rw [Nat.factorization_gcd hx hy, Nat.factorization_mul hga hgb, Nat.factorization_gcd ha₁ ha₂,
    Nat.factorization_gcd hb₁ hb₂, Nat.factorization_mul ha₁ hb₂, Nat.factorization_mul ha₂ hb₁]
  simp only [Finsupp.inf_apply, Finsupp.add_apply]
  have c₁ : a₁.factorization p = 0 ∨ b₁.factorization p = 0 := by
    by_contra h
    push Not at h
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.2 h.1)
    have := Nat.Coprime.coprime_dvd_left
      (Nat.dvd_of_factorization_pos h.1) (Nat.Coprime.coprime_dvd_right
        (Nat.dvd_of_factorization_pos h.2) h₁)
    exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)
  have c₂ : a₂.factorization p = 0 ∨ b₂.factorization p = 0 := by
    by_contra h
    push Not at h
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.2 h.1)
    have := Nat.Coprime.coprime_dvd_left
      (Nat.dvd_of_factorization_pos h.1) (Nat.Coprime.coprime_dvd_right
        (Nat.dvd_of_factorization_pos h.2) h₂)
    exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)
  rcases c₁ with h | h <;> rcases c₂ with h' | h' <;> simp only [h, h'] <;> omega
