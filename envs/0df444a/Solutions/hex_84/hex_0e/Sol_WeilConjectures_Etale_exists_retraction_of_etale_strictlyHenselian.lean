-- Prove2me | solution 1 for WeilConjectures.Etale.exists_retraction_of_etale_strictlyHenselian
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:25.361315+00:00
-- url     : https://prove2.me/submissions/bc1c2768-e811-4256-8486-ac0582dbe22c

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_retraction_of_etale_strictlyHenselian`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open Polynomial IsLocalRing

namespace WeilConjectures.Etale

private theorem mem_range_of_simple_root {k L : Type*} [Field k] [IsSepClosed k] [Field L]
    [Algebra k L] (p : k[X]) (hp : p ≠ 0) (y : L) (h0 : aeval y p = 0)
    (h1 : aeval y (derivative p) ≠ 0) : ∃ c : k, algebraMap k L c = y := by
  have hint : IsIntegral k y := (show IsAlgebraic k y from ⟨p, hp, h0⟩).isIntegral
  obtain ⟨r, hr⟩ := minpoly.dvd k y h0
  have hμ : aeval y (derivative (minpoly k y)) ≠ 0 := by
    intro h
    apply h1
    rw [hr, derivative_mul, map_add, map_mul, map_mul, h, minpoly.aeval]
    ring
  have hsep : (minpoly k y).Separable :=
    (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2
      (fun h ↦ hμ (by rw [h, map_zero]))
  have hdeg := IsSepClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint) hsep
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k y hdeg
  exact ⟨c, hc⟩

/-- Retractions of étale algebras over a strictly henselian ring -/
theorem _root_.solution {R A Ω : Type*} [CommRing R]
    [HenselianLocalRing R] [IsSepClosed (ResidueField R)] [CommRing A] [Algebra R A]
    [Algebra.Etale R A] [Field Ω] [Algebra R Ω]
    (hΩ : ∀ r : R, algebraMap R Ω r = 0 ↔ r ∈ maximalIdeal R) (v : A →ₐ[R] Ω) :
    ∃ τ : A →ₐ[R] R, (Algebra.ofId R Ω).comp τ = v := by
  let q : Ideal A := RingHom.ker v.toRingHom
  have : q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨f, hfq, hst⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) q
  let B := Localization.Away f
  let P : StandardEtalePresentation R B := hst.nonempty_standardEtalePresentation.some
  let L := Ω

  have hunit : ∀ y : Submonoid.powers f, IsUnit (v (y : A)) := by
    rintro ⟨_, n, rfl⟩
    change IsUnit (v (f ^ n))
    rw [map_pow]
    refine IsUnit.pow n (isUnit_iff_ne_zero.2 ?_)
    exact hfq
  let φ : B →ₐ[R] L := IsLocalization.liftAlgHom (M := Submonoid.powers f) hunit
  have hφA : ∀ a : A, φ (algebraMap A B a) = v a := fun a ↦
    IsLocalization.lift_eq _ a

  have hker : ∀ r : R, algebraMap R L r = 0 ↔ r ∈ maximalIdeal R := hΩ
  have : IsLocalHom (algebraMap R L) := ⟨fun r hr ↦ by
    by_contra h
    exact hr.ne_zero ((hker r).2 ((mem_maximalIdeal r).2 h))⟩
  let ι : ResidueField R →+* L := ResidueField.lift (algebraMap R L)
  let _ : Algebra (ResidueField R) L := ι.toAlgebra
  have : IsScalarTower R (ResidueField R) L := IsScalarTower.of_algebraMap_eq (fun r ↦ by
    change algebraMap R L r = ι (residue R r)
    rw [ResidueField.lift_residue_apply])

  obtain ⟨hx0, hxg⟩ := P.hasMap
  obtain ⟨p₁, p₂, n, hcond⟩ := P.cond
  have hder : IsUnit (aeval P.x (derivative P.f)) := by
    have h := congrArg (aeval P.x) hcond
    rw [map_add, map_mul, map_mul, hx0, zero_mul, add_zero, map_pow] at h
    exact isUnit_of_mul_isUnit_left (h ▸ hxg.pow n)
  let y : L := φ P.x
  have hmapf : ∀ p : R[X], aeval y (p.map (algebraMap R (ResidueField R))) = φ (aeval P.x p) := by
    intro p
    rw [aeval_map_algebraMap, aeval_algHom_apply]
  have hf0 : P.f.map (algebraMap R (ResidueField R)) ≠ 0 :=
    (P.monic_f.map _).ne_zero
  have hy0 : aeval y (P.f.map (algebraMap R (ResidueField R))) = 0 := by
    rw [hmapf, hx0, map_zero]
  have hy1 : aeval y (derivative (P.f.map (algebraMap R (ResidueField R)))) ≠ 0 := by
    rw [derivative_map, hmapf]
    exact ((hder.map φ).ne_zero)
  obtain ⟨c, hc⟩ := mem_range_of_simple_root _ hf0 y hy0 hy1
  obtain ⟨a₀, rfl⟩ := residue_surjective c

  have hval : ∀ p : R[X], ι (residue R (p.eval a₀)) = φ (aeval P.x p) := by
    intro p
    rw [← hmapf, ← hc]
    change ι (residue R (p.eval a₀)) = aeval (ι (residue R a₀)) (p.map (algebraMap R _))
    rw [aeval_def, eval₂_map]
    exact (eval₂_at_apply (ι.comp (residue R)) a₀).symm
  have hιinj : Function.Injective ι := ι.injective
  have h1 : P.f.eval a₀ ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    apply hιinj
    rw [hval, hx0, map_zero, map_zero]
  have h2 : IsUnit ((derivative P.f).eval a₀) := by
    rw [← residue_ne_zero_iff_isUnit]
    intro h
    have := hval (derivative P.f)
    rw [h, map_zero] at this
    exact (hder.map φ).ne_zero this.symm
  obtain ⟨a, ha, ham⟩ := HenselianLocalRing.is_henselian P.f P.monic_f a₀ h1 h2
  have hres : residue R a = residue R a₀ := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact ham
  have hpa : ∀ p : R[X], residue R (p.eval a) = residue R (p.eval a₀) := by
    intro p
    rw [← eval₂_hom, ← eval₂_hom, hres]
  have hmap : P.HasMap a := by
    refine ⟨by simpa [aeval_def] using ha, ?_⟩
    rw [← residue_ne_zero_iff_isUnit]
    rw [coe_aeval_eq_eval, hpa]
    intro h
    have := hval P.g
    rw [h, map_zero] at this
    exact (hxg.map φ).ne_zero this.symm

  let τB : B →ₐ[R] R := (P.lift a hmap).comp P.equivRing.toAlgHom
  have hτx : τB P.x = a := by
    change P.lift a hmap (P.equivRing P.x) = a
    rw [P.equivRing_x, P.lift_X]
  let τ : A →ₐ[R] R := τB.comp (IsScalarTower.toAlgHom R A B)
  refine ⟨τ, ?_⟩

  have hcomp : (IsScalarTower.toAlgHom R (ResidueField R) L).comp
      ((Algebra.ofId R (ResidueField R)).comp τB) = φ := by
    refine P.hom_ext ?_
    change ι (residue R (τB P.x)) = φ P.x
    rw [hτx, hres]
    exact hc
  ext b
  have h := congrArg (fun g : B →ₐ[R] L ↦ g (algebraMap A B b)) hcomp
  simp only [AlgHom.comp_apply] at h
  rw [hφA] at h
  rw [← h]
  rfl

end WeilConjectures.Etale
end

end
