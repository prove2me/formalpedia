-- Prove2me | solution 3 for Lean4LPD.LayerCounterexample.herm_input
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:54.720045+00:00
-- url     : https://prove2.me/submissions/091487bd-3c0a-425a-8164-6e0f9351b1c3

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
