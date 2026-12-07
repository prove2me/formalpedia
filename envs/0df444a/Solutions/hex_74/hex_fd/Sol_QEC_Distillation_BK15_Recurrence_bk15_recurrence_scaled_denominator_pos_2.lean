-- Prove2me | solution 2 for QEC.Distillation.BK15.Recurrence.bk15_recurrence_scaled_denominator_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:01:53.257491+00:00
-- url     : https://prove2.me/submissions/3abf5c57-9863-4ccd-a3dc-43edd795a985

import Definitions.hex_a8.hex_f9.Def_QEC_Distillation_FifteenQubitH_Protocol
import Definitions.hex_87.hex_4f.Def_QEC_Distillation_FifteenQubitH_Recurrence
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.BK15
open QEC.Distillation.BK15.Recurrence
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open NoisyInput Protocol
open scoped BigOperators TensorProduct
theorem solution (epsilon : BK15Epsilon) :
    0 < 2 * (1 + 15 * bk15_r epsilon ^ 8) := by 
  first | positivity | exact Real.exp_pos _ | exact Real.pi_pos
