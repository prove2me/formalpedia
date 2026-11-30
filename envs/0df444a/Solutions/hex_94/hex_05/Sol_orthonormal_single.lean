-- Prove2me | solution 1 for orthonormal_single
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:25:15.192747+00:00
-- url     : https://prove2.me/submissions/b4462b38-29cc-4d05-b80e-ab4274fce41a

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem solution {w : E} (hw : ‖w‖ = 1) : Orthonormal ℂ (fun _ : Fin 1 => w) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i; fin_cases j
  simp [inner_self_eq_norm_sq_to_K, hw]
