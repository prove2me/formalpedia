-- Prove2me | solution 2 for Lean4LPD.PauliString.phaseMul_one_X1_mul_Z1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:21.634762+00:00
-- url     : https://prove2.me/submissions/97287bcc-ee88-4349-9d9f-276605b44864

module
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Definitions.hex_60.hex_5e.Def_LeanPool_LowWeightPauliDynamics_Pauli_Basic
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Lean4LPD.PauliString
variable {n : ℕ} {s t u : PauliString n}
theorem solution : phaseMul 1 (X1 * Z1) = Y1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
