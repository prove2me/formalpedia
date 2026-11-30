-- Prove2me | solution 1 for posTrace_conj_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:46:37.675639+00:00
-- url     : https://prove2.me/submissions/474c2844-c4c6-405d-9c8a-e71b55fa8500

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_c0.hex_b4.Thm_diagSum_conj
public import Theorems.hex_75.hex_b8.Thm_orthonormal_star_comp

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {M : E →L[ℂ] E} (hM : M ∈ unitary (E →L[ℂ] E)) (A : E →L[ℂ] E) :
    posTrace (M * A * star M) ≤ posTrace A := by
  refine iSup_le fun n => iSup_le fun v => iSup_le fun hv => ?_
  rw [diagSum_conj]
  exact le_iSup_of_le n (le_iSup_of_le _ (le_iSup_of_le (orthonormal_star_comp hM hv) le_rfl))
