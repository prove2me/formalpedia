-- Prove2me | solution 3 for QEC.Distillation.BK15.Threshold.bk15Bias_eq_recurrence_bias
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:23.323808+00:00
-- url     : https://prove2.me/submissions/8586c13f-62b6-45f3-83db-b5dc577acb1d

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold bk15Bias; try unfold epsilon.epsilon; try unfold bk15_r; first | rfl | ring | abel | norm_num | simp_all | grind)
