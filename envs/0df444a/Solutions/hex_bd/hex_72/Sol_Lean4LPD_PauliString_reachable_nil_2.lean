-- Prove2me | solution 2 for Lean4LPD.PauliString.reachable_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:23:38.735956+00:00
-- url     : https://prove2.me/submissions/60616f8b-4f56-4f53-b6f6-087a6f5755d8

module
public import Definitions.hex_3f.hex_9d.Def_LeanPool_LowWeightPauliDynamics_Pauli_Weight
public import Definitions.hex_f0.hex_10.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerWitness
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Lean4LPD.PauliString
variable {n kh : ℕ} {G H p q : PauliString n} {L : List (PauliString n)} {S T : Finset (Fin n)}
theorem solution (p : PauliString n) : reachable [] p = {p} := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold reachable; first | rfl | simp_all | ring | omega | grind | aesop)
