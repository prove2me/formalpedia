-- Prove2me | solution 3 for QEC.Distillation.OneQubitMagic.hadamard_conj_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:42:17.863507+00:00
-- url     : https://prove2.me/submissions/bc31c560-ae79-4d8b-9b2f-efefb8abee9c

import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_fa.hex_4b.Def_QEC_Distillation_Universality_OneQubitClifford
set_option autoImplicit false
open QEC
open QEC.Distillation
open QEC.Distillation.OneQubitMagic
open Semantics Semantics.Qubit
open scoped BigOperators
noncomputable section
theorem solution :
    hadamardTransport.conjOperator (1 : Operator QubitSpace) = 1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Operator; try unfold QubitSpace; first | rfl | simp_all | ring | omega | grind | aesop)
