-- Prove2me | solution 2 for Lean4LPD.LayerCounterexample.herm_P6_sign
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:07.020871+00:00
-- url     : https://prove2.me/submissions/734fbb23-412f-438d-abe0-cb1eed3918e6

module
public import Definitions.hex_30.hex_e1.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerFlow
public import Definitions.hex_5a.hex_ce.Def_LeanPool_LowWeightPauliDynamics_Pauli_Discard
public import Definitions.hex_33.hex_86.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerCounterexample
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.LayerCounterexample
open PauliString LayerWitness Finset
attribute [local irreducible] layerAct
theorem solution : herm (cls P₆) = phaseMul 2 P₆ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
