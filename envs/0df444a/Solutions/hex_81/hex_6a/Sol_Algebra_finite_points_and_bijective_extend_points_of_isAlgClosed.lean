-- Prove2me | solution 1 for Algebra.finite_points_and_bijective_extend_points_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @tomasz
-- created : 2026-11-28T10:35:21.625055+00:00
-- url     : https://prove2.me/submissions/ed54d488-c571-40a7-988d-bf36c60be183

import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Basic

set_option autoImplicit false

namespace PhilipponFiniteAlgebraPoints

/-- A finite algebra over a field has finitely many rational points. -/
theorem finite_points {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] : Finite (A →ₐ[K] K) := by
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  let point (f : A →ₐ[K] K) : PrimeSpectrum A :=
    ⟨RingHom.ker f, RingHom.ker_isPrime f⟩
  apply Finite.of_injective point
  intro f g h
  have hker : RingHom.ker f = RingHom.ker g :=
    congrArg PrimeSpectrum.asIdeal h
  ext x
  have hx : x - algebraMap K A (f x) ∈ RingHom.ker f := by
    change f (x - algebraMap K A (f x)) = 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  rw [hker] at hx
  change g (x - algebraMap K A (f x)) = 0 at hx
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hx
  exact hx.symm

/-- Extending an algebraically closed field preserves the rational points
of a finite algebra, with the bijection given by extending scalars. -/
theorem bijective_extend_points
    {K E A : Type*} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [Module.Finite K A] :
    Function.Bijective (fun f : A →ₐ[K] K => (Algebra.ofId K E).comp f) := by
  constructor
  · intro f g h
    ext x
    exact (algebraMap K E).injective (congrArg (fun u : A →ₐ[K] E => u x) h)
  · intro f
    let : Module.Finite K f.range :=
      Module.Finite.of_surjective f.rangeRestrict.toLinearMap f.rangeRestrict_surjective
    let : Algebra.IsIntegral K f.range := inferInstance
    let e : K ≃ₐ[K] f.range :=
      AlgEquiv.ofBijective (Algebra.ofId K f.range) IsAlgClosed.algebraMap_bijective_of_isIntegral
    refine ⟨e.symm.toAlgHom.comp f.rangeRestrict, ?_⟩
    ext x
    exact congrArg Subtype.val (e.apply_symm_apply (f.rangeRestrict x))

end PhilipponFiniteAlgebraPoints

theorem solution
    {K E A : Type*} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [Module.Finite K A] :
    Finite (A →ₐ[K] K) ∧
      Function.Bijective (fun f : A →ₐ[K] K => (Algebra.ofId K E).comp f) := by 
  exact ⟨PhilipponFiniteAlgebraPoints.finite_points,
    PhilipponFiniteAlgebraPoints.bijective_extend_points⟩
