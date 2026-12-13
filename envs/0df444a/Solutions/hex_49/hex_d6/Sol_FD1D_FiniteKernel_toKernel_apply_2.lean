-- Prove2me | solution 2 for FD1D.FiniteKernel.toKernel_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:11.170726+00:00
-- url     : https://prove2.me/submissions/9d0b0ada-60a0-4b26-9906-8a5aa96fb018

import Mathlib
import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge
set_option autoImplicit true
open FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped BigOperators ENNReal
open FD1D.FiniteKernel
variable {α : Type*} [Fintype α]
theorem solution [MeasurableSpace α] [MeasurableSingletonClass α]
    (K : FiniteKernel α) (x : α) :
    K.toKernel x = (K.rowLaw x).toMeasure := by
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
  | (try unfold K.toKernel; try unfold K.rowLaw; try unfold toMeasure; first | rfl | simp_all | ring | omega | grind | aesop)
