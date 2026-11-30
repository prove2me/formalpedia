-- Prove2me | solution 1 for blockProj_isSymmetric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:31.955946+00:00
-- url     : https://prove2.me/submissions/5661a271-7aca-47b8-96d8-1b37198e2c36

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T₀ : F →ₗ[ℂ] F} (hT : T₀.IsSymmetric) (hn : finrank ℂ F = n)
theorem _root_.solution (v : ℝ) : (blockProj hT hn v).IsSymmetric := by
  intro x y
  simp only [blockProj, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_conj_symm, mul_comm]
