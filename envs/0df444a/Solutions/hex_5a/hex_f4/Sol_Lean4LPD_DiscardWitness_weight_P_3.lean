-- Prove2me | solution 3 for Lean4LPD.DiscardWitness.weight_P
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:22:16.681161+00:00
-- url     : https://prove2.me/submissions/2e7debfc-e1e7-4344-a466-743eb975161e

module
public import Definitions.hex_d6.hex_65.Def_LeanPool_LowWeightPauliDynamics_Pauli_TrotterTruncate
public import Definitions.hex_03.hex_03.Def_LeanPool_LowWeightPauliDynamics_Pauli_DiscardWitness
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.DiscardWitness
open Finset PauliString
theorem solution : weight P = 1 := by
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
  | (try unfold weight; first | rfl | ring | abel | norm_num | simp_all | grind)
