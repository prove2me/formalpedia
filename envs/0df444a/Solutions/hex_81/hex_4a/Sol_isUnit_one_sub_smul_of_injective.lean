-- Prove2me | solution 1 for isUnit_one_sub_smul_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:20:43.078513+00:00
-- url     : https://prove2.me/submissions/698eaceb-0090-436e-99a1-a08b8d3f0b17

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem _root_.solution (U : F →L[ℂ] F) (β : ℝ)
    (h : ∀ y, y ≠ 0 → (U - exp (β * I) • 1) y ≠ 0) : IsUnit (1 - exp (-(β * I)) • U) := by
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ?_
  have hi : Function.Injective ((1 - exp (-(β * I)) • U : F →L[ℂ] F) : F →ₗ[ℂ] F) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    by_contra hy0
    apply h y hy0
    have hy' : y - exp (-(β * I)) • U y = 0 := by simpa using hy
    have : (U - exp (β * I) • 1) y = -exp (β * I) • (y - exp (-(β * I)) • U y) := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, smul_sub, smul_smul, neg_smul, neg_mul,
        ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
      abel
    rw [this, hy', smul_zero]
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
