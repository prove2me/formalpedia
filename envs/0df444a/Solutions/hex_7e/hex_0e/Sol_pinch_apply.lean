-- Prove2me | solution 1 for pinch_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:10:00.426231+00:00
-- url     : https://prove2.me/submissions/803a637b-8cff-4b84-9687-352534d59099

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
theorem _root_.solution (D : F →ₗ[ℂ] F) (x : F) :
    pinch hT hn D x = ∑ v ∈ Finset.univ.image (hT.eigenvalues hn),
      blockProj hT hn v (D (blockProj hT hn v x)) := by
  simp [pinch, LinearMap.sum_apply]
