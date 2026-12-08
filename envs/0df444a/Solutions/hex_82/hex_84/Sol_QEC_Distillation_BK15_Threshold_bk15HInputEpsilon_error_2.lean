-- Prove2me | solution 2 for QEC.Distillation.BK15.Threshold.bk15HInputEpsilon_error
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:13:10.344337+00:00
-- url     : https://prove2.me/submissions/10c099cc-aed8-41f0-bea1-7eaead076bb1

import Definitions.hex_87.hex_4f.Def_QEC_Distillation_FifteenQubitH_Recurrence
import Definitions.hex_5b.hex_56.Def_QEC_Distillation_FifteenQubitH_Threshold
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.BK15
open QEC.Distillation.BK15.Threshold
open Semantics Semantics.Qubit
open NoisyInput Protocol Recurrence
open OneQubitMagic
theorem solution
    (rho : DensityOperator QubitSpace)
    (hpositive : 0 < bk15HInputError rho)
    (hleHalf : bk15HInputError rho <= 1 / 2) :
    (bk15HInputEpsilon rho hpositive hleHalf).epsilon = bk15HInputError rho := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
