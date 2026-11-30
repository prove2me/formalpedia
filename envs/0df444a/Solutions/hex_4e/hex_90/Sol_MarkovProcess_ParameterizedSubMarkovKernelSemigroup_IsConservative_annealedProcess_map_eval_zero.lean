-- Prove2me | solution 1 for MarkovProcess.ParameterizedSubMarkovKernelSemigroup.IsConservative.annealedProcess_map_eval_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-30T09:57:58.04346+00:00
-- url     : https://prove2.me/submissions/d09afac7-3001-4823-874e-6476911bcd1a

import Definitions.hex_24.hex_7b.Def_MarkovProcess_V3H_Parameterized_Annealed_005d5fdd
import Definitions.hex_bb.hex_dc.Def_MarkovProcess_V3H_Parameterized_ContinuousProcessProperties_61cc1965
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Denumerable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.Fin.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.CompNotation
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Kolmogorov
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UrysohnsLemma

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Properties of the parameterized continuous-path process

Every property of the continuous-path process of a single semigroup, as exposed in
`MarkovProcess/Main.lean`, restated for the measurably parameterized process
`ParameterizedSubMarkovKernelSemigroup.IsConservative.continuousProcess P hP` at a point
`(theta, x)` of the parameter-and-state space.  The hypotheses are the fibrewise ones: fibrewise
conservativity `hP`, fibrewise Feller property `hFeller` where the single-semigroup statement needs
it, and fibrewise Kolmogorov regularity `hK`.

Every proof is a transport through the exact fibre identity
`IsConservative.continuousProcess_apply`; consumers never need that identity themselves.  The
restarted kernels are written as the parameterized kernel composed with the map
`omega ↦ (theta, omega (T omega))`, so that the parameter is carried along the restart.

Main statements: `continuousProcess_map_eval`, `continuousProcess_map_eval_zero` (and its kernel
form `continuousProcess_map_eval_zero'`), `continuousProcess_map_finiteEvaluation`,
`continuousProcess_map_finiteEvaluation_denseTime`, `continuousProcess_map_shift`,
`continuousProcess_restrict_map_shift`, `continuousProcess_restrict_map_shift_stoppingTime`,
`continuousProcess_condExp_shift`, `continuousProcess_condExp_shift_stoppingTime`,
`continuousProcess_condExp_shift_countableStoppingTime`.
-/

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MarkovProcess

namespace ContinuousPath

variable {alpha : Type*} [TopologicalSpace alpha] [MeasurableSpace alpha] [BorelSpace alpha]



end ContinuousPath

namespace ParameterizedSubMarkovKernelSemigroup

variable {Theta alpha : Type*} [MeasurableSpace Theta] [MetricSpace alpha] [CompleteSpace alpha]
  [MeasurableSpace alpha] [BorelSpace alpha] [SecondCountableTopology alpha] [Nonempty alpha]

variable (P : ParameterizedSubMarkovKernelSemigroup Theta alpha) (hP : P.IsConservative)

section Fibre







end Fibre

section Marginals



/-- The parameterized process starts where it is told: at `(theta, x)` the time-zero coordinate
has law the Dirac measure at `x`. -/
theorem IsConservative.continuousProcess_map_eval_zero (hK : P.KolmogorovRegular hP)
    (theta : Theta) (x : alpha) :
    (IsConservative.continuousProcess P hP (theta, x)).map (fun omega ↦ omega 0) =
      Measure.dirac x := by
  have hmeas : Measurable (fun omega : ContinuousPath alpha ↦ omega 0) :=
    ContinuousPath.measurable_coordinateProcess (alpha := alpha) 0
  rw [IsConservative.continuousProcess_apply, ← Kernel.map_apply _ hmeas,
    SubMarkovKernelSemigroup.IsConservative.continuousProcess_map_eval_zero _ _ (hK theta),
    Kernel.id_apply]





variable [LocallyCompactSpace alpha]
  (hFeller : ∀ theta, (P.toSubMarkovKernelSemigroup theta).IsFellerKernelSemigroup)

include hFeller









variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [CompleteSpace E]







end Marginals

end ParameterizedSubMarkovKernelSemigroup

end MarkovProcess


/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# The annealed law of a parameterized continuous-path process

For a measurably parameterized family of semigroups with quenched continuous-path process
`Q : Kernel (Theta × alpha) (ContinuousPath alpha)` and a law `mu` on the parameter space, the
**annealed process** is the kernel from the starting state to path space obtained by averaging
the parameter,

  `annealedProcess P hP mu x = ∫ Q (theta, x) mu(dtheta)`

(`annealedProcess_apply`, as a `Measure.bind`).  This file records the facts a consumer needs to
pass between quenched and annealed expectations: the annealed process is a Markov kernel when
`mu` is a probability law; annealed expectations are the `mu`-averages of quenched expectations
(`lintegral_annealedProcess`, `integral_annealedProcess`); and the annealed finite-dimensional
distributions and starting law are the averages of the quenched ones
(`annealedProcess_map_finiteEvaluation_apply`, `annealedProcess_map_eval_zero`).

The annealed process is in general not Markov in the probabilistic sense (the averaged law does
not have the Markov property); nothing of that kind is claimed.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace MarkovProcess.ParameterizedSubMarkovKernelSemigroup

variable {Theta alpha : Type*} [MeasurableSpace Theta] [MetricSpace alpha] [CompleteSpace alpha]
  [MeasurableSpace alpha] [BorelSpace alpha] [SecondCountableTopology alpha] [Nonempty alpha]

variable (P : ParameterizedSubMarkovKernelSemigroup Theta alpha) (hP : P.IsConservative)
variable (mu : Measure Theta) [SFinite mu]



omit [SFinite mu] in
/-- Freezing the starting state, the quenched law is a measurable function of the parameter. -/
theorem IsConservative.measurable_continuousProcess_prodMk (x : alpha) :
    Measurable fun theta ↦ IsConservative.continuousProcess P hP (theta, x) :=
  (IsConservative.continuousProcess P hP).measurable.comp (measurable_id.prodMk measurable_const)

/-- The annealed law at a starting point is the `mu`-average of the quenched laws. -/
theorem IsConservative.annealedProcess_apply (x : alpha) :
    IsConservative.annealedProcess P hP mu x =
      mu.bind (fun theta ↦ IsConservative.continuousProcess P hP (theta, x)) := by
  rw [IsConservative.annealedProcess, Kernel.comp_apply, Kernel.prod_apply, Kernel.const_apply,
    Kernel.id_apply, Measure.prod_dirac]
  have hpm : Measurable fun theta : Theta ↦ (theta, x) := measurable_prodMk_right
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (IsConservative.measurable_continuousProcess_prodMk P hP x).aemeasurable,
    lintegral_map ((IsConservative.continuousProcess P hP).measurable_coe hs) hpm]







variable [LocallyCompactSpace alpha]





end MarkovProcess.ParameterizedSubMarkovKernelSemigroup


open MarkovProcess
open MarkovProcess.ParameterizedSubMarkovKernelSemigroup
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# The annealed law of a parameterized continuous-path process

For a measurably parameterized family of semigroups with quenched continuous-path process
`Q : Kernel (Theta × alpha) (ContinuousPath alpha)` and a law `mu` on the parameter space, the
**annealed process** is the kernel from the starting state to path space obtained by averaging
the parameter,

  `annealedProcess P hP mu x = ∫ Q (theta, x) mu(dtheta)`

(`annealedProcess_apply`, as a `Measure.bind`).  This file records the facts a consumer needs to
pass between quenched and annealed expectations: the annealed process is a Markov kernel when
`mu` is a probability law; annealed expectations are the `mu`-averages of quenched expectations
(`lintegral_annealedProcess`, `integral_annealedProcess`); and the annealed finite-dimensional
distributions and starting law are the averages of the quenched ones
(`annealedProcess_map_finiteEvaluation_apply`, `annealedProcess_map_eval_zero`).

The annealed process is in general not Markov in the probabilistic sense (the averaged law does
not have the Markov property); nothing of that kind is claimed.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal


variable {Theta alpha : Type*} [MeasurableSpace Theta] [MetricSpace alpha] [CompleteSpace alpha]
  [MeasurableSpace alpha] [BorelSpace alpha] [SecondCountableTopology alpha] [Nonempty alpha]

variable (P : ParameterizedSubMarkovKernelSemigroup Theta alpha) (hP : P.IsConservative)
variable (mu : Measure Theta) [SFinite mu]













variable [LocallyCompactSpace alpha]



namespace MarkovProcess.ParameterizedSubMarkovKernelSemigroup.IsConservative
end MarkovProcess.ParameterizedSubMarkovKernelSemigroup.IsConservative
open MarkovProcess.ParameterizedSubMarkovKernelSemigroup.IsConservative
omit [LocallyCompactSpace alpha] in

theorem solution [IsProbabilityMeasure mu]
    (hK : P.KolmogorovRegular hP) (x : alpha) :
    (IsConservative.annealedProcess P hP mu x).map (fun omega ↦ omega 0) = Measure.dirac x := by
  have hmeas0 : Measurable (fun omega : ContinuousPath alpha ↦ omega 0) :=
    ContinuousPath.measurable_coordinateProcess (alpha := alpha) 0
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hmeas0 hs, IsConservative.annealedProcess_apply,
    Measure.bind_apply (hmeas0 hs)
      (IsConservative.measurable_continuousProcess_prodMk P hP x).aemeasurable]
  have hfib : ∀ theta, IsConservative.continuousProcess P hP (theta, x)
      ((fun omega : ContinuousPath alpha ↦ omega 0) ⁻¹' s) = Measure.dirac x s := by
    intro theta
    rw [← Measure.map_apply hmeas0 hs, IsConservative.continuousProcess_map_eval_zero P hP hK]
  rw [lintegral_congr hfib, lintegral_const, measure_univ, mul_one]
