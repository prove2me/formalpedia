-- Prove2me | solution 3 for Lean4LPD.LayerCounterexample.herm_P6_sign
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:32:44.168162+00:00
-- url     : https://prove2.me/submissions/d115b99a-1b9c-4bb6-8bb5-c6d606d40fdd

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold cls; try unfold phaseMul; first | rfl | ring | abel | norm_num | simp_all | grind)
