-- Prove2me | solution 2 for QEC.Distillation.KT19PrimeQuditCSS.CubicRowFamily.encodedCode_encode_eq_encodingLinearMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:20:54.559357+00:00
-- url     : https://prove2.me/submissions/1b5ceffd-6226-45c1-b8d9-a311415241c9

import Definitions.hex_c5.hex_f2.Def_QEC_Distillation_Core_TransversalGate
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Definitions.hex_71.hex_4e.Def_QEC_Distillation_PrimeQuditProtocol_CubicCSS
set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.KT19PrimeQuditCSS
open Semantics
open scoped BigOperators
universe u
attribute [local instance] QEC.Distillation.KT19PrimeQuditCSS.primeQuditRegisterLabelFintype
attribute [local instance] primeQuditRegisterLabelFintype
open QEC.Distillation.KT19PrimeQuditCSS.CubicRowFamily
variable {p : Nat} [NeZero p] {Logical Stabilizer Site : Type u}
variable [Fintype Logical] [Fintype Stabilizer] [Fintype Site]
attribute [local instance] QEC.Distillation.KT19PrimeQuditCSS.CubicRowFamily._p2m_local_instance_d01bce0bd8_633
attribute [local instance] QEC.Distillation.KT19PrimeQuditCSS.CubicRowFamily._p2m_local_instance_d01bce0bd8_634
attribute [local instance] QEC.Distillation.KT19PrimeQuditCSS.CubicRowFamily._p2m_local_instance_d01bce0bd8_635
theorem solution (R : CubicRowFamily p Logical Stabilizer Site)
    (psi : PrimeQuditRegister p Logical) :
    R.encodedCode.encode psi = R.encodingLinearMap psi := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
