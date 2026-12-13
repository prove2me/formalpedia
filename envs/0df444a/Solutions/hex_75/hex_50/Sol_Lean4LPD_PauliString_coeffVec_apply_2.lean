-- Prove2me | solution 2 for Lean4LPD.PauliString.coeffVec_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:27.684777+00:00
-- url     : https://prove2.me/submissions/b40ebe79-c025-4c35-9be2-9fb83ceafe0b

module
public import Definitions.hex_1c.hex_16.Def_LeanPool_LowWeightPauliDynamics_Pauli_Trace
public import Definitions.hex_3f.hex_9d.Def_LeanPool_LowWeightPauliDynamics_Pauli_Weight
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Definitions.hex_dd.hex_ab.Def_LeanPool_LowWeightPauliDynamics_Pauli_Coeff
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Finset
open Lean4LPD.PauliString
variable {n : ℕ}
theorem solution (O : Matrix (Bits n) (Bits n) ℂ) (p : PauliIndex n) :
    (coeffVec O).ofLp p = coeff O p := by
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
  | (try unfold coeffVec; try unfold ofLp; try unfold coeff; first | rfl | simp_all | ring | omega | grind | aesop)
