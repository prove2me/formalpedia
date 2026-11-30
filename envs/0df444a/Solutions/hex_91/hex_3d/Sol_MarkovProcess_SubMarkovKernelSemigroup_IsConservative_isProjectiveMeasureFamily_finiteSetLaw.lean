-- Prove2me | solution 1 for MarkovProcess.SubMarkovKernelSemigroup.IsConservative.isProjectiveMeasureFamily_finiteSetLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-30T10:23:55.36711+00:00
-- url     : https://prove2.me/submissions/e73254dd-f312-4e74-9615-981fcd5a147f

import Definitions.hex_33.hex_ff.Def_MarkovProcess_V3H_FiniteTime_KernelRestriction_041bf9e5
import Definitions.hex_c6.hex_f0.Def_MarkovProcess_V3H_FiniteTime_ProjectiveFamily_1eff0efa
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.Fin.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.KernelLemmas

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Finite-set finite-time laws

This file reindexes the ordered finite-time kernels by finite sets of times and proves their
Mathlib-native projectivity. It does not assert or construct a projective-limit measure.
-/

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory

namespace MarkovProcess
namespace SubMarkovKernelSemigroup

variable {α : Type*} [MeasurableSpace α]



















namespace IsConservative









end IsConservative
end SubMarkovKernelSemigroup
end MarkovProcess


open MarkovProcess
open MarkovProcess.SubMarkovKernelSemigroup
open MarkovProcess.SubMarkovKernelSemigroup.IsConservative
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Finite-set finite-time laws

This file reindexes the ordered finite-time kernels by finite sets of times and proves their
Mathlib-native projectivity. It does not assert or construct a projective-limit measure.
-/

open MeasureTheory ProbabilityTheory


variable {α : Type*} [MeasurableSpace α]


























namespace MarkovProcess.SubMarkovKernelSemigroup.IsConservative

end MarkovProcess.SubMarkovKernelSemigroup.IsConservative
open MarkovProcess.SubMarkovKernelSemigroup.IsConservative
theorem solution (P : SubMarkovKernelSemigroup α)
    (hP : P.IsConservative) (x : α) :
    IsProjectiveMeasureFamily (α := fun _ : NNReal ↦ α)
      (fun I : Finset NNReal ↦ finiteSetLaw P I x) := by
  intro I J hJI
  change finiteSetKernel P J x =
    Measure.map (Finset.restrict₂ (π := fun _ ↦ α) hJI) (finiteSetKernel P I x)
  rw [← Kernel.map_apply _ (Finset.measurable_restrict₂ (X := fun _ ↦ α) hJI)]
  exact congrArg (fun K : Kernel α (J → α) ↦ K x)
    (hP.finiteSetKernel_map_restrict₂ P hJI)
