-- Prove2me | solution 2 for Lean4LPD.LayerCounterexample.herm_input
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:53.990162+00:00
-- url     : https://prove2.me/submissions/775ed203-c82d-4045-97d4-33ab26cee8ca

module
public import Definitions.hex_30.hex_e1.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerFlow
public import Definitions.hex_5a.hex_ce.Def_LeanPool_LowWeightPauliDynamics_Pauli_Discard
public import Definitions.hex_33.hex_86.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerCounterexample
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.LayerCounterexample
open PauliString LayerWitness Finset
theorem solution : herm (cls (Z (3 : Fin 8))) = Z 3 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
