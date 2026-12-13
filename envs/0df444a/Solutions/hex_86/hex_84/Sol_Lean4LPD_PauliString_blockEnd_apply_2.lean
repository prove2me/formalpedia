-- Prove2me | solution 2 for Lean4LPD.PauliString.blockEnd_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:02:55.628878+00:00
-- url     : https://prove2.me/submissions/86b91617-ddd9-42bf-a96a-7456970f80d8

module
public import Definitions.hex_d6.hex_65.Def_LeanPool_LowWeightPauliDynamics_Pauli_TrotterTruncate
public import Definitions.hex_43.hex_18.Def_LeanPool_LowWeightPauliDynamics_Pauli_TruncationError
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Lean4LPD.PauliString
open Finset
variable {n : ℕ}
theorem solution (Gs : ℕ → PauliString n) (θ : ℕ → ℝ)
    (period : ℕ) (A : Matrix (Bits n) (Bits n) ℂ) :
    blockEnd Gs θ period A = traj Gs θ A period := by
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
  | (try unfold blockEnd; try unfold period; try unfold traj; first | rfl | simp_all | ring | omega | grind | aesop)
