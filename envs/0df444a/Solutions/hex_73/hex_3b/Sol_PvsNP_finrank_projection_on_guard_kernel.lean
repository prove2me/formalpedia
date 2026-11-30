-- Prove2me | solution 1 for PvsNP.finrank_projection_on_guard_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T23:04:21.811843+00:00
-- url     : https://prove2.me/submissions/ecd8c980-99d8-4302-8502-9a270508a57f

import Lean.Elab.Tactic.Omega
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

theorem solution {K A B C : Type*} [Field K]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    (projection : A →ₗ[K] B) (guard : A →ₗ[K] C)
    (onto : Function.Surjective projection) :
    Module.finrank K B ≤
      Module.finrank K (projection.comp guard.ker.subtype).range + Module.finrank K C := by
  let restricted : guard.ker →ₗ[K] B := projection.comp guard.ker.subtype
  let lift : restricted.ker →ₗ[K] projection.ker :=
    (guard.ker.subtype.comp restricted.ker.subtype).codRestrict projection.ker (fun x =>
      LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.property))
  have injective : Function.Injective lift := by
    intro x y same
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun p : projection.ker => p.val) same
  have kernelBound : Module.finrank K restricted.ker ≤ Module.finrank K projection.ker :=
    LinearMap.finrank_le_finrank_of_injective (f := lift) injective
  have guardBound : Module.finrank K guard.range ≤ Module.finrank K C := Submodule.finrank_le _
  have projectionParts := projection.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top] at projectionParts
  have guardParts := guard.finrank_range_add_finrank_ker
  have restrictedParts := restricted.finrank_range_add_finrank_ker
  change Module.finrank K B ≤ Module.finrank K restricted.range + Module.finrank K C
  omega
