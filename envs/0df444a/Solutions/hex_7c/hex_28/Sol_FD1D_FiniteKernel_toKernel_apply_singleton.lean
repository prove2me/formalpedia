-- Prove2me | solution 1 for FD1D.FiniteKernel.toKernel_apply_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:55:49.944313+00:00
-- url     : https://prove2.me/submissions/7c91f58e-218c-48a2-83ff-6e12312f2318

import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Theorems.hex_92.hex_aa.Thm_FD1D_FiniteKernel_rowLaw_mass
import Theorems.hex_49.hex_d6.Thm_FD1D_FiniteKernel_toKernel_apply
import Theorems.hex_56.hex_b4.Thm_FD1D_FiniteLaw_toMeasure_apply_singleton
attribute [local simp] FD1D.FiniteKernel.rowLaw_mass
attribute [local simp] FD1D.FiniteKernel.toKernel_apply
attribute [local simp] FD1D.FiniteLaw.toMeasure_apply_singleton



set_option autoImplicit true
open FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.FiniteKernel
variable {α : Type*} [Fintype α]
namespace FD1D.FiniteKernel
theorem _root_.solution [MeasurableSpace α]
    [MeasurableSingletonClass α] (K : FiniteKernel α) (x y : α) :
    K.toKernel x ({y} : Set α) = ENNReal.ofReal (K x y) := by
  rw [toKernel_apply, FiniteLaw.toMeasure_apply_singleton, rowLaw_mass]
end FD1D.FiniteKernel
