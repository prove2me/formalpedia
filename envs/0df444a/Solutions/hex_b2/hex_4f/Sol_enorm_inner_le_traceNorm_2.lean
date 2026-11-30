-- Prove2me | solution 2 for enorm_inner_le_traceNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:58:41.616139+00:00
-- url     : https://prove2.me/submissions/ff84993f-9021-4ff0-986a-89a0d16a25ea

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_94.hex_05.Thm_orthonormal_single

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution (T : E →L[ℂ] E) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖⟪u, T v⟫_ℂ‖ₑ ≤ traceNorm T := by
  refine le_trans ?_ (le_iSup_of_le 1 (le_iSup_of_le (fun _ => u) (le_iSup_of_le (fun _ => v)
    (le_iSup_of_le (orthonormal_single hu) (le_iSup_of_le (orthonormal_single hv) le_rfl)))))
  simp
