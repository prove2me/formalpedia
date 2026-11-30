-- Prove2me | solution 1 for orthonormal_star_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:55:52.401771+00:00
-- url     : https://prove2.me/submissions/8ba47ede-deb0-4d22-9229-0fba273feeef

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {M : E →L[ℂ] E} (hM : M ∈ unitary (E →L[ℂ] E)) {n : ℕ}
    {v : Fin n → E} (hv : Orthonormal ℂ v) : Orthonormal ℂ (fun i => star M (v i)) := by
  rw [orthonormal_iff_ite] at hv ⊢
  intro i j
  rw [← hv i j, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.star_eq_adjoint,
    Unitary.mul_star_self_of_mem hM, ContinuousLinearMap.one_apply]
