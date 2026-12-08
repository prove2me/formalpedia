-- Prove2me | solution 3 for QEC.Distillation.BK15.Recurrence.bk15_recurrence_scaled_denominator_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:36:48.980631+00:00
-- url     : https://prove2.me/submissions/fd000426-0cf3-4186-8caa-ffd987a8f475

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
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold bk15_r; try unfold epsilon; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
