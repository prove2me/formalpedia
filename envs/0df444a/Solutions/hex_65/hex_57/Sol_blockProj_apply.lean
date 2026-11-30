-- Prove2me | solution 1 for blockProj_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:47.388289+00:00
-- url     : https://prove2.me/submissions/a31ba71a-7d40-41b7-a863-539c95481183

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
theorem _root_.solution (v : ℝ) (x : F) :
    blockProj hT hn v (T₀ x) = (v : ℂ) • blockProj hT hn v x := by
  refine ob_ext (hT.eigenvectorBasis hn) fun j => ?_
  rw [inner_blockProj, inner_smul_right, inner_blockProj]
  split_ifs with h
  · rw [← hT, hT.apply_eigenvectorBasis, inner_smul_left, h]; simp
  · simp
