-- Prove2me | solution 2 for QEC.Distillation.threeWordTransport_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:08:44.921015+00:00
-- url     : https://prove2.me/submissions/fa042c00-6552-4443-9fd6-48dde1a94743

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
  rfl
