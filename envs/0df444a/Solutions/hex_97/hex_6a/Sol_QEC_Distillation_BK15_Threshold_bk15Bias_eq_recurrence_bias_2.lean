-- Prove2me | solution 2 for QEC.Distillation.BK15.Threshold.bk15Bias_eq_recurrence_bias
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:53.036523+00:00
-- url     : https://prove2.me/submissions/70245bf7-9017-4595-9c06-8701a5d73091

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
theorem solution (epsilon : BK15Epsilon) :
    bk15Bias epsilon.epsilon = bk15_r epsilon := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
