-- Prove2me | solution 1 for inner_blockProj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:19:37.367358+00:00
-- url     : https://prove2.me/submissions/7cad09f3-0dc8-4486-94cc-f4e46d06b1f5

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
theorem _root_.solution (v : ℝ) (j : Fin n) (x : F) :
    ⟪hT.eigenvectorBasis hn j, blockProj hT hn v x⟫_ℂ =
      if hT.eigenvalues hn j = v then ⟪hT.eigenvectorBasis hn j, x⟫_ℂ else 0 := by
  simp only [blockProj, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_smul_right,
    OrthonormalBasis.inner_eq_ite, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp
