-- Prove2me | solution 1 for WeilConjectures.Etale.standardEtale_algHom_ext_of_isLocalRing
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:29:46.628388+00:00
-- url     : https://prove2.me/submissions/b56afafb-57ba-45f7-8e84-ee9eec94bb0a

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.standardEtale_algHom_ext_of_isLocalRing`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open Polynomial

/-- Morphisms from a standard étale algebra to a local ring are determined modulo the maximal ideal -/
theorem _root_.solution
    {R T Ω : Type*} [CommRing R] [CommRing T] [IsLocalRing T] [Field Ω] [Algebra R T]
    (φ : T →+* Ω) (hφ : ∀ x, φ x = 0 ↔ x ∈ IsLocalRing.maximalIdeal T)
    (P : StandardEtalePair R) {χ₁ χ₂ : P.Ring →ₐ[R] T}
    (h : φ (χ₁ P.X) = φ (χ₂ P.X)) : χ₁ = χ₂ := by
  apply P.hom_ext
  set a := χ₁ P.X with ha
  set a' := χ₂ P.X with ha'
  let F : T[X] := P.f.map (algebraMap R T)
  have hroot (χ : P.Ring →ₐ[R] T) : F.eval (χ P.X) = 0 := by
    have h0 : aeval (χ P.X) P.f = 0 := by
      rw [aeval_algHom_apply, P.hasMap_X.1, map_zero]
    rwa [aeval_def, eval₂_eq_eval_map] at h0
  have hder : IsUnit (F.derivative.eval a) := by
    obtain ⟨p₁, p₂, n, hc⟩ := P.cond
    have hg : IsUnit (aeval a P.g) := by
      rw [ha, aeval_algHom_apply]
      exact P.hasMap_X.2.map χ₁
    have hc' := congrArg (aeval a) hc
    simp only [map_add, map_mul, map_pow] at hc'
    have hfa : aeval a P.f = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      exact hroot χ₁
    rw [hfa, zero_mul, add_zero] at hc'
    have hu : IsUnit (aeval a (derivative P.f) * aeval a p₁) := by
      rw [hc']
      exact hg.pow n
    have hd := isUnit_of_mul_isUnit_left hu
    rwa [aeval_def, eval₂_eq_eval_map, ← derivative_map] at hd
  set d := a' - a with hd
  have hdm : d ∈ IsLocalRing.maximalIdeal T := by
    rw [← hφ, hd, map_sub, h, sub_self]
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion F a d
  rw [show a + d = a' by rw [hd]; ring, hroot χ₂, hroot χ₁, zero_add] at hk
  have hunit : IsUnit (F.derivative.eval a + k * d) := by
    by_contra hn
    have hm : F.derivative.eval a + k * d ∈ IsLocalRing.maximalIdeal T :=
      (IsLocalRing.mem_maximalIdeal _).2 hn
    have hkd : k * d ∈ IsLocalRing.maximalIdeal T := Ideal.mul_mem_left _ k hdm
    have : F.derivative.eval a ∈ IsLocalRing.maximalIdeal T := by
      have := Ideal.sub_mem _ hm hkd
      rwa [add_sub_cancel_right] at this
    exact (IsLocalRing.mem_maximalIdeal _).1 this hder
  have hz : (F.derivative.eval a + k * d) * d = 0 := by
    rw [hk]; ring
  have : d = 0 := (hunit.mul_right_eq_zero).1 hz
  rw [hd, sub_eq_zero] at this
  exact this.symm
end

end
