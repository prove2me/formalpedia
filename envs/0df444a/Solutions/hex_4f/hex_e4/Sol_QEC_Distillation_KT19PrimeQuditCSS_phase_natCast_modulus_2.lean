-- Prove2me | solution 2 for QEC.Distillation.KT19PrimeQuditCSS.phase_natCast_modulus
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:54.054645+00:00
-- url     : https://prove2.me/submissions/49478491-153b-4b2c-b7ba-bb6316878552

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
theorem solution (p : Nat) [NeZero p] : phase p (p : ZMod p) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
