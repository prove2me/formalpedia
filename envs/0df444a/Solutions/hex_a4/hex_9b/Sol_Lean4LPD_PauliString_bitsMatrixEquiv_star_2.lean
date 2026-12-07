-- Prove2me | solution 2 for Lean4LPD.PauliString.bitsMatrixEquiv_star
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:44:17.857712+00:00
-- url     : https://prove2.me/submissions/08d1ecaf-c8e2-4218-a02d-3f9e96f2fadc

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
