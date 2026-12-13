-- Prove2me | solution 2 for Lean4LPD.PauliString.trotterStepTraj_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:18.068029+00:00
-- url     : https://prove2.me/submissions/5c2c9d47-251d-401f-8e40-9d215c40f048

module
public import Definitions.hex_5a.hex_ce.Def_LeanPool_LowWeightPauliDynamics_Pauli_Discard
public import Definitions.hex_d6.hex_65.Def_LeanPool_LowWeightPauliDynamics_Pauli_TrotterTruncate
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Lean4LPD.PauliString
open Finset
variable {n : ℕ}
theorem solution (Gs : ℕ → PauliString n) (θ : ℕ → ℝ)
    (period wstar : ℕ) (O : Matrix (Bits n) (Bits n) ℂ) :
    trotterStepTraj Gs θ period wstar O 0 = O := by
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
  | (try unfold trotterStepTraj; try unfold period; try unfold wstar; first | rfl | simp_all | ring | omega | grind | aesop)
