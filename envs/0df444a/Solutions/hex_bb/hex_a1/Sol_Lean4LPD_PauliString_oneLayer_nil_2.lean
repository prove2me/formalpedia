-- Prove2me | solution 2 for Lean4LPD.PauliString.oneLayer_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:23:38.380705+00:00
-- url     : https://prove2.me/submissions/488ec39a-1d1a-4975-8bf2-041e8e8aa833

module
public import Definitions.hex_3f.hex_9d.Def_LeanPool_LowWeightPauliDynamics_Pauli_Weight
public import Definitions.hex_f0.hex_10.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerWitness
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Lean4LPD.PauliString
variable {n kh : ℕ} {G H p q : PauliString n} {L : List (PauliString n)} {S T : Finset (Fin n)}
theorem solution (p : PauliString n) : oneLayer [] p = {p} := by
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
  | (try unfold oneLayer; first | rfl | simp_all | ring | omega | grind | aesop)
