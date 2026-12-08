-- Prove2me | solution 3 for OpenQuantumProblem35.permuteState_refl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:44:51.03517+00:00
-- url     : https://prove2.me/submissions/3e83ec7d-1540-4f37-80ce-3559144db50b

module
public import Mathlib
public import Definitions.hex_86.hex_2a.Def_AME125_Defs
set_option autoImplicit false
@[expose] public section
public section
open scoped BigOperators
open OpenQuantumProblem35
theorem solution {n d : ℕ} (ψ : StateVector n d) :
    permuteState (Equiv.refl (Fin n)) ψ = ψ := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold permuteState; try unfold Equiv.refl; first | rfl | omega | ring | norm_num | simp_all | grind)
