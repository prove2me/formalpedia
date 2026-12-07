-- Prove2me | solution 3 for MarkovProcess.SubMarkovKernelSemigroup.jointKernel_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:52:41.107915+00:00
-- url     : https://prove2.me/submissions/bcd9aef3-8699-4411-98cb-44fcedd107d3

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
import Mathlib.Probability.Kernel.Composition.Comp
import Definitions.hex_a5.hex_8b.Def_MarkovProcess_SubMarkovKernelSemigroup
import Definitions.hex_de.hex_c5.Def_MarkovProcess_KernelIntegral
import Definitions.hex_ca.hex_9f.Def_MarkovProcess_JointKernel

open MeasureTheory ProbabilityTheory MarkovProcess
open scoped ENNReal
variable {α : Type*} [MeasurableSpace α]
variable (P : SubMarkovKernelSemigroup α)
theorem solution (p : NNReal × α) : P.jointKernel p = P p.1 p.2 := by 
  rfl
