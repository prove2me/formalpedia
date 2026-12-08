-- Prove2me | solution 3 for Lean4LPD.DiscardWitness.sympForm_G_P
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:22:36.146075+00:00
-- url     : https://prove2.me/submissions/8387e7f9-9c5f-46f3-b927-59b7e311c0ac

module
public import Definitions.hex_d6.hex_65.Def_LeanPool_LowWeightPauliDynamics_Pauli_TrotterTruncate
public import Definitions.hex_03.hex_03.Def_LeanPool_LowWeightPauliDynamics_Pauli_DiscardWitness
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.DiscardWitness
open Finset PauliString
theorem solution : sympForm G P = 1 := by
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
  | (try unfold sympForm; first | rfl | ring | abel | norm_num | simp_all | grind)
