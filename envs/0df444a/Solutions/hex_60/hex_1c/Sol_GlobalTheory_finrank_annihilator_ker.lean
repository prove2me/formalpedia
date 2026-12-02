-- Prove2me | solution 1 for GlobalTheory.finrank_annihilator_ker
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:26:11.185244+00:00
-- url     : https://prove2.me/submissions/de117088-2a53-4843-a735-43959ac7bd75

import Mathlib.RingTheory.Unramified.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped TensorProduct

theorem solution {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Algebra.FormallyUnramified K A] [Algebra.EssFiniteType K A] (ε : A →ₐ[K] K) :
    Module.finrank K ((RingHom.ker ε).annihilator.restrictScalars K) = 1 := by
  let F : A ⊗[K] A →ₐ[K] A := Algebra.TensorProduct.lift (AlgHom.id K A)
    ((Algebra.ofId K A).comp ε) (fun _ _ => Commute.all _ _)
  have hF (a b : A) : F (a ⊗ₜ[K] b) = a * algebraMap K A (ε b) := rfl
  let e : A := F (Algebra.FormallyUnramified.elem K A)
  have hmul (a : A) : a * e = algebraMap K A (ε a) * e := by
    have h := congrArg F (Algebra.FormallyUnramified.one_tmul_mul_elem (R := K) a)
    simpa only [map_mul, hF, one_mul, map_one, mul_one, e] using h.symm
  have hcomp : ε.comp F = ε.comp (Algebra.TensorProduct.lmul' K) := by
    apply Algebra.TensorProduct.ext
    · ext a
      simp [F]
    · ext a
      simp [F]
  have he : ε e = 1 := by
    change (ε.comp F) (Algebra.FormallyUnramified.elem K A) = 1
    rw [hcomp, AlgHom.comp_apply, Algebra.FormallyUnramified.lmul_elem, map_one]
  have heJ : e ∈ (RingHom.ker ε).annihilator := by
    apply Submodule.mem_annihilator.mpr
    intro a ha
    have ha0 : ε a = 0 := ha
    change e * a = 0
    rw [mul_comm, hmul, ha0, map_zero, zero_mul]
  let J : Submodule K A := (RingHom.ker ε).annihilator.restrictScalars K
  have hx (x : J) : (x : A) = (ε x) • e := by
    have hm : e - 1 ∈ RingHom.ker ε := by
      change ε (e - 1) = 0
      rw [map_sub, he, map_one, sub_self]
    have hz := Submodule.mem_annihilator.mp x.property _ hm
    change (x : A) * (e - 1) = 0 at hz
    rw [mul_sub, mul_one, sub_eq_zero] at hz
    calc
      (x : A) = (x : A) * e := hz.symm
      _ = algebraMap K A (ε x) * e := hmul x
      _ = (ε x) • e := (Algebra.smul_def _ _).symm
  let f : J →ₗ[K] K := ε.toLinearMap.comp J.subtype
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      rw [hx x, hx y]
      change ε (x : A) = ε (y : A) at h
      rw [h]
    · intro k
      refine ⟨⟨k • e, J.smul_mem k heJ⟩, ?_⟩
      change ε (k • e) = k
      rw [map_smul, he, smul_eq_mul, mul_one]
  exact (LinearEquiv.ofBijective f hf).finrank_eq.trans (CommSemiring.finrank_self K)

#check solution
#print axioms solution
