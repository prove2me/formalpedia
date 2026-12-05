-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.isDomain_of_X_adic
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:27.683932+00:00
-- url     : https://prove2.me/submissions/a3c3fd2b-aa5d-4379-b5c8-4a65b86f3696

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.isDomain_of_X_adic`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial IsLocalRing CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

section THens

variable (A : Type) [CommRing A] (I : Ideal A)

/-- A domain criterion by X-adic approximation -/
theorem _root_.solution {B T : Type} [CommRing B] [IsDomain B] [CommRing T] [Nontrivial T]
    (ι : B[X] →+* T)
    (hK : ∀ y : T, (∀ n : ℕ, y ∈ Ideal.span {ι X} ^ n) → y = 0)
    (h1 : ∀ (n : ℕ) (y : T), ∃ p : B[X], y - ι p ∈ Ideal.span {ι X} ^ n)
    (h2 : ∀ (n : ℕ) (p : B[X]), ι p ∈ Ideal.span {ι X} ^ n → X ^ n ∣ p) : IsDomain T := by
  refine @NoZeroDivisors.to_isDomain T _ _ ⟨fun {x y} hxy ↦ ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨hx, hy⟩ := hne
  obtain ⟨a, ha⟩ : ∃ a, x ∉ Ideal.span {ι X} ^ a := by
    by_contra h; push Not at h; exact hx (hK x h)
  obtain ⟨b, hb⟩ : ∃ b, y ∉ Ideal.span {ι X} ^ b := by
    by_contra h; push Not at h; exact hy (hK y h)
  obtain ⟨p, hp⟩ := h1 (a + b) x
  obtain ⟨q, hq⟩ := h1 (a + b) y

  have hnd : ∀ (z : T) (r : B[X]) (c : ℕ), z ∉ Ideal.span {ι X} ^ c → c ≤ a + b →
      z - ι r ∈ Ideal.span {ι X} ^ (a + b) → ¬ X ^ c ∣ r := by
    intro z r c hz hc hzr hd
    obtain ⟨r', rfl⟩ := hd
    apply hz
    have e1 : z - ι (X ^ c * r') ∈ Ideal.span {ι X} ^ c := Ideal.pow_le_pow_right hc hzr
    have e2 : ι (X ^ c * r') ∈ Ideal.span {ι X} ^ c := by
      rw [map_mul, map_pow, Ideal.span_singleton_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    simpa using Ideal.add_mem _ e1 e2
  have hpa := hnd x p a ha (by omega) hp
  have hqb := hnd y q b hb (by omega) hq
  have hpq : ι (p * q) ∈ Ideal.span {ι X} ^ (a + b) := by
    have e : ι (p * q) = x * y - ((x - ι p) * y + ι p * (y - ι q)) := by rw [map_mul]; ring
    rw [e, hxy, zero_sub]
    exact (Ideal.neg_mem_iff _).mpr
      (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hq))
  have hdvd := h2 _ _ hpq

  have hord : ∀ (r : B[X]) (c : ℕ), ¬ X ^ c ∣ r → r ≠ 0 ∧ r.natTrailingDegree < c := by
    intro r c hr
    rw [X_pow_dvd_iff] at hr
    push Not at hr
    obtain ⟨d, hd, hne⟩ := hr
    refine ⟨fun h ↦ hne (by rw [h, coeff_zero]), ?_⟩
    exact lt_of_le_of_lt (natTrailingDegree_le_of_ne_zero hne) hd
  obtain ⟨hp0, hpt⟩ := hord p a hpa
  obtain ⟨hq0, hqt⟩ := hord q b hqb
  rw [X_pow_dvd_iff] at hdvd
  have hlt : (p * q).natTrailingDegree < a + b := by
    rw [natTrailingDegree_mul hp0 hq0]; omega
  have := hdvd _ hlt
  exact (mul_ne_zero hp0 hq0) (trailingCoeff_eq_zero.mp this)

end THens

end WeilConjectures.PoincareDuality.AcycLocal
end

end
