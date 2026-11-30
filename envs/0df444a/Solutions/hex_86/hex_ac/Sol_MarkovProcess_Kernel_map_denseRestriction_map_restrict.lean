-- Prove2me | solution 1 for MarkovProcess.Kernel.map_denseRestriction_map_restrict
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-28T15:38:00.797322+00:00
-- url     : https://prove2.me/submissions/c97a49f7-3d5b-44db-bfc7-0900ff021f76

import Definitions.hex_95.hex_1b.Def_MarkovProcess_Continuity_DenseTimeContinuousExtension
import Definitions.hex_5b.hex_9f.Def_MarkovProcess_Continuity_DenseTimeContinuousLaw
import Definitions.hex_e1.hex_50.Def_MarkovProcess_Continuity_DyadicChaining
import Definitions.hex_29.hex_6a.Def_MarkovProcess_Continuity_DyadicFloor
import Definitions.hex_2f.hex_9a.Def_MarkovProcess_Continuity_DyadicIncrements
import Definitions.hex_ca.hex_f9.Def_MarkovProcess_Continuity_GlobalDyadicFloorModification
import Definitions.hex_04.hex_93.Def_MarkovProcess_Continuity_KolmogorovTimeShift
import Definitions.hex_8c.hex_2e.Def_MarkovProcess_Continuity_ShiftedUnitModification
import Definitions.hex_3d.hex_da.Def_MarkovProcess_DenseTime_ConditionalKernel
import Definitions.hex_a2.hex_cb.Def_MarkovProcess_DenseTime_PhysicalReindex
import Definitions.hex_ee.hex_86.Def_MarkovProcess_DenseTime_PrefixKernel
import Definitions.hex_16.hex_40.Def_MarkovProcess_DenseTime_PrefixRecursion
import Definitions.hex_80.hex_f9.Def_MarkovProcess_DenseTime_Trajectory
import Definitions.hex_7a.hex_4f.Def_MarkovProcess_Feller_BackwardC0Recursion
import Definitions.hex_25.hex_36.Def_MarkovProcess_Feller_Semigroup
import Definitions.hex_d3.hex_90.Def_MarkovProcess_FiniteTime_CoordinateProductActiveReduction
import Definitions.hex_77.hex_47.Def_MarkovProcess_FiniteTime_CoordinateProductNormalization
import Definitions.hex_fb.hex_e2.Def_MarkovProcess_FiniteTime_FiniteProductCoordinateNormalForm
import Definitions.hex_83.hex_b5.Def_MarkovProcess_FiniteTime_FiniteProductStoneWeierstrass
import Definitions.hex_6c.hex_dd.Def_MarkovProcess_FiniteTime_FiniteSetKernelCompactTestTransport
import Definitions.hex_80.hex_ce.Def_MarkovProcess_FiniteTime_Kernel
import Definitions.hex_24.hex_45.Def_MarkovProcess_FiniteTime_ProjectiveFamily
import Definitions.hex_e7.hex_f8.Def_MarkovProcess_Kernel_Basic_SourceClosedV3
import Definitions.hex_ec.hex_40.Def_MarkovProcess_Kernel_C0_SourceClosedV3
import Definitions.hex_9c.hex_13.Def_MarkovProcess_Kernel_Integral_SourceClosedV3
import Definitions.hex_c9.hex_d6.Def_MarkovProcess_Kernel_KernelSemigroup_SourceClosedV3
import Definitions.hex_f6.hex_82.Def_MarkovProcess_Kernel_KolmogorovMoments_SourceClosedV3
import Definitions.hex_3b.hex_09.Def_MarkovProcess_Kernel_PositiveC0OperatorMeasure
import Definitions.hex_c6.hex_4f.Def_MarkovProcess_Main
import Definitions.hex_c4.hex_0e.Def_MarkovProcess_Path_Basic_SourceClosedV3
import Definitions.hex_28.hex_58.Def_MarkovProcess_Path_DenseFiltration
import Definitions.hex_24.hex_c2.Def_MarkovProcess_Path_Polish_SourceClosedV3
import Definitions.hex_93.hex_09.Def_MarkovProcess_Restart_RationalRestart
import Definitions.hex_54.hex_e7.Def_MarkovProcess_Restart_RationalRestrictedRestart
import Definitions.hex_60.hex_2f.Def_MarkovProcess_Semigroup_Basic_SourceClosedV3
import Definitions.hex_72.hex_ff.Def_MarkovProcess_Time_CountableDenseTime
import Definitions.hex_08.hex_08.Def_MarkovProcess_Time_DenseTimeHistory
import Definitions.hex_4a.hex_51.Def_MarkovProcess_Time_FiniteDenseApproximationOrdered
import Definitions.hex_b2.hex_66.Def_MarkovProcess_Time_FiniteGridIncrement
import Definitions.hex_d7.hex_2b.Def_MarkovProcess_Time_FiniteOrderedTimes
import Definitions.hex_88.hex_04.Def_MarkovProcess_Trajectory_AllTimeFiniteMarginals
import Definitions.hex_e9.hex_c5.Def_MarkovProcess_Trajectory_Basic
import Definitions.hex_5f.hex_09.Def_MarkovProcess_Trajectory_FiniteMarginals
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
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MarkovProcess MarkovProcess.Kernel
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Reindexing finite rational coordinates by physical time

A finite set of dense rational times is canonically equivalent to its image in `NNReal`.  This
file records the induced measurable path reindexing and its compatibility with continuous-path
evaluation.  No probability-law or Markov claim is made.
-/

namespace MarkovProcess

noncomputable section

namespace DenseTime

open SubMarkovKernelSemigroup





end DenseTime

namespace DenseTimePath

open SubMarkovKernelSemigroup

variable {alpha : Type*}





variable [MeasurableSpace alpha]

/-- Reindexing a finite physical-time path by its dense labels is measurable. -/
theorem measurable_pullbackPhysicalSet (I : Finset DenseTime) :
    Measurable (pullbackPhysicalSet (alpha := alpha) I) := by
  rw [measurable_pi_iff]
  intro t
  exact measurable_pi_apply (DenseTime.physicalSetEquiv I t)

omit [MeasurableSpace alpha] in
/-- Evaluating a continuous path on physical rational times and reindexing gives restriction of
its dense-time path. -/
theorem pullbackPhysicalSet_evaluation (I : Finset DenseTime)
    [TopologicalSpace alpha] (omega : ContinuousPath alpha) :
    pullbackPhysicalSet I
        (fun t : denseTimePhysicalSet I ↦ omega t) =
      I.restrict (ContinuousPath.denseRestriction omega) := by
  funext t
  rfl
end DenseTimePath
end
end MarkovProcess
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# The continuous-path Markov process of a Feller semigroup

This is the entry point of the library: for a conservative sub-Markov kernel semigroup `P` on a
nonempty, locally compact Polish state space it names the continuous-path process
`continuousProcess P hP`, restates under quotable names the properties proved for that process
elsewhere in the library, and proves that it is the unique Markov kernel into continuous paths
with the finite-dimensional distributions of `P`.

Every statement carries the Kolmogorov regularity hypothesis `P.KolmogorovRegular hP`, which is
what gives the dense-time trajectory of `P` a continuous modification.  The shift and restart
statements carry in addition the Feller hypothesis `P.IsFellerKernelSemigroup`; the uniqueness
statements carry neither Feller continuity nor local compactness.

Nothing here asserts a Hunt-process property, and no statement covers a stopping time that can be
infinite.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal




variable {alpha : Type*} [TopologicalSpace alpha]






noncomputable section DenseFiniteEvaluation

variable {alpha beta : Type*} [TopologicalSpace alpha] [MeasurableSpace alpha]
  [BorelSpace alpha] [MeasurableSpace beta]


theorem solution
    (kappa : Kernel beta (ContinuousPath alpha)) (I : Finset DenseTime) :
    (kappa.map ContinuousPath.denseRestriction).map I.restrict =
      (kappa.map (ContinuousPath.finsetEvaluation
        (SubMarkovKernelSemigroup.denseTimePhysicalSet I))).map
          (DenseTimePath.pullbackPhysicalSet I) := by
  have hEvaluate : Measurable (ContinuousPath.finsetEvaluation (alpha := alpha)
      (SubMarkovKernelSemigroup.denseTimePhysicalSet I)) := by
    rw [measurable_pi_iff]
    intro t
    exact ContinuousPath.measurable_coordinateProcess (alpha := alpha) (t : NNReal)
  have hfun : I.restrict ∘ ContinuousPath.denseRestriction (alpha := alpha) =
      DenseTimePath.pullbackPhysicalSet I ∘ ContinuousPath.finsetEvaluation
        (SubMarkovKernelSemigroup.denseTimePhysicalSet I) := by
    funext path
    exact (DenseTimePath.pullbackPhysicalSet_evaluation I path).symm
  rw [← Kernel.map_comp_right kappa ContinuousPath.measurable_denseRestriction
      (Finset.measurable_restrict I), hfun,
    Kernel.map_comp_right kappa hEvaluate (DenseTimePath.measurable_pullbackPhysicalSet I)]
