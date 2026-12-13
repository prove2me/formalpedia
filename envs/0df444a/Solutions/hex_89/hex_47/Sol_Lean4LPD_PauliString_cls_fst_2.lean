-- Prove2me | solution 2 for Lean4LPD.PauliString.cls_fst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:18.18752+00:00
-- url     : https://prove2.me/submissions/fc325a58-6a98-480c-9f49-5b26e82e7b41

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
theorem solution (s : PauliString n) : (cls s).1 = s.x := by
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
  | (try unfold cls; try unfold s.x; first | rfl | simp_all | ring | omega | grind | aesop)
