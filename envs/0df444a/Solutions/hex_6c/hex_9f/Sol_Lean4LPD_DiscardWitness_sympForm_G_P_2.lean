-- Prove2me | solution 2 for Lean4LPD.DiscardWitness.sympForm_G_P
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:56.522484+00:00
-- url     : https://prove2.me/submissions/eb9c0a0f-8d0d-4b6e-a412-4ffc542b8bf3

module
public import Definitions.hex_d6.hex_65.Def_LeanPool_LowWeightPauliDynamics_Pauli_TrotterTruncate
public import Definitions.hex_03.hex_03.Def_LeanPool_LowWeightPauliDynamics_Pauli_DiscardWitness
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.DiscardWitness
open Finset PauliString
theorem solution : sympForm G P = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
