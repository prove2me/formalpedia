-- Prove2me | solution 3 for Lean4LPD.PauliString.bitsMatrixEquiv_star
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:11.898503+00:00
-- url     : https://prove2.me/submissions/0e67c650-f7de-4c5b-a26d-afa722a2e24d

module
public import Definitions.hex_dd.hex_ab.Def_LeanPool_LowWeightPauliDynamics_Pauli_Coeff
public import Definitions.hex_ce.hex_a3.Def_LeanPool_LowWeightPauliDynamics_Pauli_Tensor
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.PauliString
open Matrix Finset
theorem solution (n : ℕ) (A : Matrix (Bits n) (Bits n) ℂ) :
    bitsMatrixEquiv n (star A) = star (bitsMatrixEquiv n A) := by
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
  | (try unfold bitsMatrixEquiv; try unfold star; first | rfl | omega | ring | norm_num | simp_all | grind)
