-- Prove2me | solution 2 for Lean4LPD.PauliString.pauliNorm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:02:08.879103+00:00
-- url     : https://prove2.me/submissions/28ef63d0-e442-421a-bfaa-2c14b7e83a19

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
theorem solution (O : Matrix (Bits n) (Bits n) ℂ) : 0 ≤ pauliNorm O := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
