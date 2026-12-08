-- Prove2me | solution 3 for QEC.Distillation.threeWordTransport_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:50.357112+00:00
-- url     : https://prove2.me/submissions/59cd6605-0591-459e-bfe5-0f9ca6e36bb7

import Definitions.hex_89.hex_be.Def_QEC_Distillation_MultiplicativeQuditProtocol_Register
import Definitions.hex_71.hex_c2.Def_QEC_Semantics_Core_ComputationalTensor
import Definitions.hex_3b.hex_9a.Def_QEC_Distillation_MultiplicativeQuditProtocol_TensorRegister
set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation
open Semantics
open scoped TensorProduct BigOperators
variable (F J K : Type) [Fintype F] [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
theorem solution
    (psi : EuclideanSpace Complex ((J → F) × (J → F) × (J → F)))
    (a : (J → F) × (J → F) × (J → F)) :
    threeWordTransport F J psi (threeWordEquiv F J a) = psi a := by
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
  | (try unfold threeWordTransport; try unfold psi; try unfold threeWordEquiv; first | rfl | simp_all | ring | omega | grind | aesop)
