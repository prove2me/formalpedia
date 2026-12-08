-- Prove2me | solution 4 for MarkovProcess.SubMarkovKernelSemigroup.jointKernel_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:45:59.333844+00:00
-- url     : https://prove2.me/submissions/56b0ce78-3d93-4ca3-a152-37af2af62fec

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
  | (try unfold P.jointKernel; first | rfl | simp_all | ring | omega | grind | aesop)
