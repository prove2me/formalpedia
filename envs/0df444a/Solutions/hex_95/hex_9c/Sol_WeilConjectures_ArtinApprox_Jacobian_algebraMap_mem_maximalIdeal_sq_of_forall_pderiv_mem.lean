-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.Jacobian.algebraMap_mem_maximalIdeal_sq_of_forall_pderiv_mem
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:42:33.888026+00:00
-- url     : https://prove2.me/submissions/1bf8f7fb-c9c5-4c11-8741-3bac8a7a9e86

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.Jacobian.algebraMap_mem_maximalIdeal_sq_of_forall_pderiv_mem`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox.Jacobian

open IsLocalRing MvPolynomial

universe u v

section Key

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ]

/-- A polynomial vanishing with all partial derivatives at a point with separable residue field lies in the square of the maximal ideal -/
theorem _root_.solution
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra K A] [Algebra (MvPolynomial σ K) A]
    [IsScalarTower K (MvPolynomial σ K) A] [Algebra.FormallySmooth K (ResidueField A)]
    {g : MvPolynomial σ K} (hg : algebraMap _ A g ∈ maximalIdeal A)
    (hd : ∀ v, algebraMap _ A (pderiv v g) ∈ maximalIdeal A) :
    algebraMap _ A g ∈ maximalIdeal A ^ 2 := by
  have hle : maximalIdeal A ^ 2 ≤ maximalIdeal A := Ideal.pow_le_self two_ne_zero
  let gB : (A ⧸ maximalIdeal A ^ 2) →ₐ[K] ResidueField A := Ideal.Quotient.factorₐ K hle
  have hgB : ∀ a : A, gB (Ideal.Quotient.mk _ a) = residue A a := fun a ↦ rfl
  have hsurj : Function.Surjective gB := Ideal.Quotient.factor_surjective hle
  set J : Ideal (A ⧸ maximalIdeal A ^ 2) :=
    RingHom.ker (gB : (A ⧸ maximalIdeal A ^ 2) →+* ResidueField A) with hJ
  have hker : ∀ x ∈ J, ∀ y ∈ J, x * y = 0 := by
    intro x hx y hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hJ, RingHom.mem_ker] at hx hy
    change gB _ = 0 at hx hy
    rw [hgB, residue_eq_zero_iff] at hx hy
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
    exact Ideal.mul_mem_mul hx hy
  have hnil : IsNilpotent J := by
    refine ⟨2, ?_⟩
    rw [pow_two J, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    rw [hker x hx y hy]
    exact Ideal.zero_mem _
  let s : ResidueField A →ₐ[K] (A ⧸ maximalIdeal A ^ 2) :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K _) gB hsurj hnil
  have hs : ∀ z, gB (s z) = z := fun z ↦
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K _) gB hsurj hnil z
  let π : MvPolynomial σ K →ₐ[K] (A ⧸ maximalIdeal A ^ 2) :=
    (Ideal.Quotient.mkₐ K _).comp (IsScalarTower.toAlgHom K (MvPolynomial σ K) A)
  have hπ : ∀ p, π p = Ideal.Quotient.mk _ (algebraMap _ A p) := fun p ↦ rfl
  let D : MvPolynomial σ K → A ⧸ maximalIdeal A ^ 2 := fun p ↦ π p - s (gB (π p))
  have hDker : ∀ p, D p ∈ J := by
    intro p
    rw [hJ, RingHom.mem_ker]
    change gB (π p - s (gB (π p))) = 0
    rw [map_sub, hs, sub_self]
  have hDmul : ∀ p q, D (p * q) = π p * D q + π q * D p := by
    intro p q
    have h0 := hker _ (hDker p) _ (hDker q)
    simp only [D, map_mul] at h0 ⊢
    linear_combination (-1 : A ⧸ maximalIdeal A ^ 2) * h0
  have hDC : ∀ a, D (C a) = 0 := by
    intro a
    simp only [D, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, sub_self]
  have hformula : ∀ p, D p = ∑ v, π (pderiv v p) * D (X v) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [hDC]
    | add p q hp hq =>
      have : D (p + q) = D p + D q := by
        simp only [D, map_add]; ring
      rw [this, hp, hq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [map_add, map_add, add_mul]
    | mul_X p w hp =>
      classical
      rw [hDmul, hp, Finset.mul_sum]
      have e : ∀ v, π (pderiv v (p * X w)) * D (X v) =
          π (X w) * (π (pderiv v p) * D (X v)) + (if w = v then π p * D (X v) else 0) := by
        intro v
        rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
        by_cases h : w = v
        · subst h; simp; ring
        · simp [h]; ring
      rw [Finset.sum_congr rfl fun v _ ↦ e v, Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      ring
  have hρ : ∀ p, algebraMap _ A p ∈ maximalIdeal A → gB (π p) = 0 := by
    intro p hp
    rw [hπ, hgB, residue_eq_zero_iff]
    exact hp
  have hDg : D g = 0 := by
    rw [hformula]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    refine hker _ ?_ _ (hDker _)
    rw [hJ, RingHom.mem_ker]
    exact hρ _ (hd v)
  have hπg : π g = 0 := by
    have : D g = π g - s (gB (π g)) := rfl
    rw [hρ g hg, map_zero, sub_zero] at this
    rw [← this, hDg]
  rwa [hπ, Ideal.Quotient.eq_zero_iff_mem] at hπg

end Key

end WeilConjectures.ArtinApprox.Jacobian
end

end
