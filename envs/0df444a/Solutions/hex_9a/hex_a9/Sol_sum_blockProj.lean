-- Prove2me | solution 1 for sum_blockProj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:52.394292+00:00
-- url     : https://prove2.me/submissions/bd9de371-3c84-41f7-a846-ec276804e654

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_0e.hex_4b.Thm_ob_ext
public import Theorems.hex_96.hex_3a.Thm_inner_blockProj

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T₀ : F →ₗ[ℂ] F} (hT : T₀.IsSymmetric) (hn : finrank ℂ F = n)
theorem _root_.solution (x : F) :
    ∑ v ∈ Finset.univ.image (hT.eigenvalues hn), blockProj hT hn v x = x := by
  refine ob_ext (hT.eigenvectorBasis hn) fun j => ?_
  rw [inner_sum]
  simp_rw [inner_blockProj]
  rw [Finset.sum_ite_eq]
  simp
