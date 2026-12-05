-- Prove2me | solution 1 for Polynomial.exists_irreducible_ker_eq_span_of_algebraicIndependent
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:02.827216+00:00
-- url     : https://prove2.me/submissions/3af6a2ee-e604-4618-9724-a490946e24aa

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Polynomial.exists_irreducible_ker_eq_span_of_algebraicIndependent`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial

/-- The kernel of evaluation at a primitive element is principal -/
theorem _root_.solution
    {K L : Type} [Field K] [Field L] [Algebra K L] {d : ℕ} (t : Fin d → L)
    (ht : AlgebraicIndependent K t) (α : L)
    (hα : ∃ Q : Polynomial (MvPolynomial (Fin d) K), Q ≠ 0 ∧
      Q.eval₂ (MvPolynomial.aeval t).toRingHom α = 0) :
    ∃ P : Polynomial (MvPolynomial (Fin d) K), Irreducible P ∧ 0 < P.natDegree ∧
      RingHom.ker (Polynomial.eval₂RingHom (MvPolynomial.aeval t).toRingHom α) = Ideal.span {P} := by
  classical
  let φ : MvPolynomial (Fin d) K →+* L := (MvPolynomial.aeval t).toRingHom
  have hφ : Function.Injective φ := ht
  let ev := Polynomial.eval₂RingHom φ α
  have hJ : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
  obtain ⟨Q, hQ0, hQ⟩ := hα
  have hQJ : Q ∈ RingHom.ker ev := hQ

  have hprod : (UniqueFactorizationMonoid.factors Q).prod ∈ RingHom.ker ev := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hQ0
    have : Q * ↑u⁻¹ = (UniqueFactorizationMonoid.factors Q).prod := by
      conv_lhs => rw [← hu]
      rw [mul_assoc, Units.mul_inv, mul_one]
    rw [← this]
    exact Ideal.mul_mem_right _ _ hQJ
  obtain ⟨P, hPf, hPJ⟩ := (hJ.multiset_prod_mem_iff_exists_mem _).mp hprod
  have hPirr : Irreducible P := UniqueFactorizationMonoid.irreducible_of_factor P hPf
  have hPdeg : 0 < P.natDegree := by
    by_contra h
    have hIdem : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have h1 : φ (P.coeff 0) = 0 := by
      have h := hPJ
      rw [RingHom.mem_ker, hIdem] at h
      simpa [ev] using h
    have h2 : P.coeff 0 = 0 := hφ (h1.trans (map_zero φ).symm)
    exact hPirr.ne_zero (by rw [hIdem, h2, map_zero])
  have hPprim : P.IsPrimitive := by
    intro r ⟨q, hq⟩
    rcases hPirr.isUnit_or_isUnit hq with h | h
    · exact Polynomial.isUnit_C.mp h
    · exfalso
      have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit h
      have : P.natDegree ≤ 0 := by
        rw [hq]
        exact (Polynomial.natDegree_C_mul_le r q).trans hq0.le
      omega
  refine ⟨P, hPirr, hPdeg, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hPJ)⟩
  intro Q' hQ'
  rw [Ideal.mem_span_singleton]
  let ψ : FractionRing (MvPolynomial (Fin d) K) →+* L := IsFractionRing.lift hφ
  have hcomp : ψ.comp (algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K))) = φ :=
    IsLocalization.lift_comp _
  let _ : Algebra (FractionRing (MvPolynomial (Fin d) K)) L := ψ.toAlgebra
  have hev : ∀ S : Polynomial (MvPolynomial (Fin d) K),
      Polynomial.aeval α (S.map (algebraMap (MvPolynomial (Fin d) K)
        (FractionRing (MvPolynomial (Fin d) K)))) = ev S := by
    intro S
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact congrArg (fun g => Polynomial.eval₂ g α S) hcomp
  have hmap0 : ∀ S : Polynomial (MvPolynomial (Fin d) K), S ≠ 0 →
      S.map (algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K))) ≠ 0 :=
    fun S hS => (Polynomial.map_ne_zero_iff (IsFractionRing.injective _ _)).mpr hS
  have hint : IsIntegral (FractionRing (MvPolynomial (Fin d) K)) α :=
    (IsAlgebraic.isIntegral ⟨_, hmap0 P hPirr.ne_zero, (hev P).trans hPJ⟩)
  have hPF : Irreducible (P.map (algebraMap (MvPolynomial (Fin d) K)
      (FractionRing (MvPolynomial (Fin d) K)))) :=
    hPprim.irreducible_iff_irreducible_map_fraction_map.mp hPirr
  have h1 := minpoly.dvd (FractionRing (MvPolynomial (Fin d) K)) α ((hev P).trans hPJ)
  have h2 := (minpoly.irreducible hint).dvd_symm hPF h1
  have h3 := minpoly.dvd (FractionRing (MvPolynomial (Fin d) K)) α ((hev Q').trans hQ')
  exact hPprim.dvd_of_fraction_map_dvd_fraction_map (h2.trans h3)

end
