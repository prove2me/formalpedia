-- Prove2me | solution 2 for Lean4LPD.PauliString.layerBlockEnd_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:02:58.521041+00:00
-- url     : https://prove2.me/submissions/a920e753-1b0c-43d8-b587-a2c84cdcd735

module
public import Definitions.hex_b9.hex_c9.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerLadder
public import Definitions.hex_43.hex_18.Def_LeanPool_LowWeightPauliDynamics_Pauli_TruncationError
public import Definitions.hex_c0.hex_a7.Def_LeanPool_LowWeightPauliDynamics_Constants_AssemblyBound
public import Definitions.hex_9b.hex_f6.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerError
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.PauliString
open Finset
variable {n : ℕ}
theorem solution (layers : ℕ → List (PauliString n × ℝ)) (Γ : ℕ)
    (A : Matrix (Bits n) (Bits n) ℂ) : layerBlockEnd layers Γ A = layerBlockTraj layers A Γ := by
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
  | (try unfold layerBlockEnd; try unfold layers; try unfold layerBlockTraj; first | rfl | simp_all | ring | omega | grind | aesop)
