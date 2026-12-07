-- Prove2me | solution 2 for Lean4LPD.PauliString.star_eq_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:03:47.550319+00:00
-- url     : https://prove2.me/submissions/7c6193b4-53e9-423d-a0fc-e4519eb83bf9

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
theorem solution (s : PauliString n) : star s = s⁻¹ := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
