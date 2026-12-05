-- Prove2me | solution 1 for Algebra.Etale.exists_lift_of_nilIdeal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:09:54.847038+00:00
-- url     : https://prove2.me/submissions/e53710b7-118e-4c6a-a5d2-53271d3d85a2

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Algebra.Etale.exists_lift_of_nilIdeal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

set_option maxHeartbeats 400000 in

/-- Étale algebras lift along nil ideals -/
theorem _root_.solution
    (R B A : Type u) [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A] [Algebra.Etale R B]
    (I : Ideal A) (hNil : ∀ x ∈ I, IsNilpotent x) (f : B →ₐ[R] A ⧸ I) :
    ∃ g : B →ₐ[R] A, (Ideal.Quotient.mkₐ R I).comp g = f := by
  classical
  obtain ⟨R0, B0, ringB0, algebraR0B0, hFgR0, hEtaleB0, ⟨e⟩⟩ :=
    Algebra.Etale.exists_subalgebra_fg ℤ R B
  letI ringModel : CommRing B0 := ringB0
  letI algebraModel : Algebra R0 B0 := algebraR0B0
  letI etaleModel : Algebra.Etale R0 B0 := hEtaleB0
  letI finiteTypeBase : Algebra.FiniteType ℤ R0 :=
    (Subalgebra.fg_iff_finiteType R0).mp hFgR0
  letI noetherianBase : IsNoetherianRing R0 :=
    Algebra.FiniteType.isNoetherianRing ℤ R0
  letI algebraBaseSource : Algebra R0 B := inferInstance
  letI sourceTower : IsScalarTower R0 R B := inferInstance
  letI algebraBaseTarget : Algebra R0 A := inferInstance
  letI targetTower : IsScalarTower R0 R A := inferInstance
  let f0 : B0 →ₐ[R0] A ⧸ I :=
    (AlgHom.liftEquiv R0 R B0 (A ⧸ I)).symm (f.comp e.symm.toAlgHom)
  obtain ⟨n, ⟨P⟩⟩ :=
    (Algebra.FiniteType.iff_exists_generators (R := R0) (S := B0)).mp inferInstance
  choose a ha using (fun k : Fin n => Ideal.Quotient.mk_surjective (f0 (P.val k)))
  let A0 : Subalgebra R0 A := Algebra.adjoin R0 (Set.range a)
  letI finiteTypeTargetModel : Algebra.FiniteType R0 A0 :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range a)
  letI noetherianTargetModel : IsNoetherianRing A0 :=
    Algebra.FiniteType.isNoetherianRing R0 A0
  let a0 : Fin n → A0 := fun k => ⟨a k, Algebra.subset_adjoin ⟨k, rfl⟩⟩
  let q0 : A0 →ₐ[R0] A ⧸ I := (Ideal.Quotient.mkₐ R0 I).comp A0.val
  have hSquare : q0.comp (MvPolynomial.aeval a0) =
      f0.comp (MvPolynomial.aeval P.val) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    change Ideal.Quotient.mk I (a k) = f0 (P.val k)
    exact ha k
  have hRange (b : B0) : f0 b ∈ q0.range := by
    apply (AlgHom.mem_range q0).mpr
    refine ⟨MvPolynomial.aeval a0 (P.σ b), ?_⟩
    have h := DFunLike.congr_fun hSquare (P.σ b)
    simpa only [AlgHom.comp_apply, P.aeval_val_σ] using h
  let f00 : B0 →ₐ[R0] q0.range := f0.codRestrict q0.range hRange
  let J : Ideal A0 := RingHom.ker q0.rangeRestrict.toRingHom
  have hKernelNil : J ≤ nilradical A0 := by
    intro z hz
    apply mem_nilradical.mpr
    have hz0 : q0.rangeRestrict z = 0 := hz
    have hq0 : q0 z = 0 := congrArg (fun t : q0.range => (t : A ⧸ I)) hz0
    have hzI : (z : A) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hq0
    exact (IsNilpotent.map_iff (f := A0.val) Subtype.val_injective).mp (hNil (z : A) hzI)
  have hFgJ : J.FG := IsNoetherian.noetherian J
  have hNilpotentJ : IsNilpotent J := hFgJ.isNilpotent_iff_le_nilradical.mpr hKernelNil
  let lift0 : B0 →ₐ[R0] A0 :=
    Algebra.FormallySmooth.liftOfSurjective f00 q0.rangeRestrict
      q0.rangeRestrict_surjective hNilpotentJ
  let psi0 : B0 →ₐ[R0] A := A0.val.comp lift0
  have hPsi0 (b : B0) : Ideal.Quotient.mk I (psi0 b) = f0 b := by
    exact congrArg (fun t : q0.range => (t : A ⧸ I))
      (Algebra.FormallySmooth.liftOfSurjective_apply f00 q0.rangeRestrict
        q0.rangeRestrict_surjective hNilpotentJ b)
  let psiTensor : R ⊗[R0] B0 →ₐ[R] A := (AlgHom.liftEquiv R0 R B0 A) psi0
  have hReduction : (Ideal.Quotient.mkₐ R I).comp psiTensor = f.comp e.symm.toAlgHom := by
    apply (AlgHom.liftEquiv R0 R B0 (A ⧸ I)).symm.injective
    apply AlgHom.ext
    intro b
    change Ideal.Quotient.mk I (psiTensor (1 ⊗ₜ[R0] b)) = f0 b
    rw [AlgHom.liftEquiv_tmul, one_smul]
    exact hPsi0 b
  refine ⟨psiTensor.comp e.toAlgHom, ?_⟩
  apply AlgHom.ext
  intro b
  change Ideal.Quotient.mk I (psiTensor (e b)) = f b
  calc
    Ideal.Quotient.mk I (psiTensor (e b)) = f (e.symm (e b)) :=
      DFunLike.congr_fun hReduction (e b)
    _ = f b := congrArg f (e.symm_apply_apply b)
end

end
