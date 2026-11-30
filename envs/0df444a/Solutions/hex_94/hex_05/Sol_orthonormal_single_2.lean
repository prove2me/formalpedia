-- Prove2me | solution 2 for orthonormal_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:15.359129+00:00
-- url     : https://prove2.me/submissions/bb27b1f0-0de5-405f-b8a1-3a456d8a4076

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution {w : E} (hw : ‖w‖ = 1) : Orthonormal ℂ (fun _ : Fin 1 => w) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp [Subsingleton.elim i j, inner_self_eq_norm_sq_to_K, hw]
