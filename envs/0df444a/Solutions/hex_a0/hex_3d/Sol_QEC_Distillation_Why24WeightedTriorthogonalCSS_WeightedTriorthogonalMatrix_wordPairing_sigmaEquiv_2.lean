-- Prove2me | solution 2 for QEC.Distillation.Why24WeightedTriorthogonalCSS.WeightedTriorthogonalMatrix.wordPairing_sigmaEquiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:34:56.810293+00:00
-- url     : https://prove2.me/submissions/5a34ebe8-baab-423e-9177-ff8fb5e0f9bb

import Definitions.hex_05.hex_6a.Def_QEC_Coding_HypergraphProduct_Distance
import Definitions.hex_5e.hex_00.Def_QEC_Coding_QuditQubitConversion_U7Gate
import Definitions.hex_4c.hex_b5.Def_QEC_Distillation_MultiplicativeQuditProtocol_Phase
import Definitions.hex_89.hex_be.Def_QEC_Distillation_MultiplicativeQuditProtocol_Register
import Definitions.hex_c5.hex_f2.Def_QEC_Distillation_Core_TransversalGate
import Definitions.hex_e3.hex_e7.Def_QEC_Distillation_ConstantOverheadProtocol_WeightedTriorthogonalCSS
set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.Why24WeightedTriorthogonalCSS
open QEC.Coding QEC.Semantics
open scoped BigOperators
open QEC.Distillation.Why24WeightedTriorthogonalCSS.WeightedTriorthogonalMatrix
variable {Logical Stabilizer Site : Type}
variable [Fintype Logical] [DecidableEq Logical]
variable [Fintype Stabilizer] [DecidableEq Stabilizer]
variable [Fintype Site] [DecidableEq Site]
theorem solution
    (R : WeightedTriorthogonalMatrix Logical Stabilizer Site)
    (x y : Why24Word Site) :
    wordPairing (R.sigmaEquiv x) y = weightedPairing R.sigma x y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
