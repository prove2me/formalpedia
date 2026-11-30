-- Prove2me | solution 1 for enorm_inner_le_traceNorm
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:26:40.91913+00:00
-- url     : https://prove2.me/submissions/1502e007-a20b-4a79-a9a7-f1c1c13189cc

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem solution (T : E →L[ℂ] E) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖⟪u, T v⟫_ℂ‖ₑ ≤ traceNorm T := by
  have hon : ∀ w : E, ‖w‖ = 1 → Orthonormal ℂ (fun _ : Fin 1 => w) := by
    intro w hw
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i; fin_cases j
    simp [inner_self_eq_norm_sq_to_K, hw]
  unfold traceNorm
  refine le_iSup_of_le 1 (le_iSup_of_le (fun _ => u) (le_iSup_of_le (fun _ => v) (le_iSup_of_le (hon u hu) (le_iSup_of_le (hon v hv) ?_))))
  simp
