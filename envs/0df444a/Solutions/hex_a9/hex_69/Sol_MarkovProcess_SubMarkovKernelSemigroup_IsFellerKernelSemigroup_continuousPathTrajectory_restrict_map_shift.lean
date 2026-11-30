-- Prove2me | solution 1 for MarkovProcess.SubMarkovKernelSemigroup.IsFellerKernelSemigroup.continuousPathTrajectory_restrict_map_shift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-31T09:53:17.557713+00:00
-- url     : https://prove2.me/submissions/a4a1431d-1fec-45db-8ffc-af30cc44553a

import Definitions.hex_02.hex_4b.Def_MarkovProcess_V3H_Feller_DensePhysicalFiniteSetContinuity_75f8b26c
import Definitions.hex_e6.hex_ed.Def_MarkovProcess_V3H_FiniteTime_MeasureFiniteRestrictionIdentification_470add42
import Definitions.hex_1c.hex_43.Def_MarkovProcess_V3H_Path_MeasureIdentification_8dc880ce
import Definitions.hex_3a.hex_b4.Def_MarkovProcess_V3H_Path_ShiftCompactTestConvergence_fc2b2de1
import Definitions.hex_08.hex_36.Def_MarkovProcess_V3H_Time_DenseTimeApproximationFromAbove_7f339f12
import Definitions.hex_6f.hex_22.Def_MarkovProcess_V3H_Trajectory_DenseRestrictionMarginals_931e4c17
import Definitions.hex_15.hex_39.Def_MarkovProcess_V3H_Trajectory_FellerRestrictedRestart_8026f3b2
import Definitions.hex_21.hex_2a.Def_MarkovProcess_V3H_Trajectory_RationalConditional_eedb6623
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Analysis.Normed.Operator.Basic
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
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UrysohnsLemma
import Theorems.hex_d4.hex_51.Thm_MarkovProcess_ContinuousPath_coordinateProcess_apply
import Theorems.hex_c9.hex_3f.Thm_MarkovProcess_Measure_eq_of_map_finiteRestriction_eq
import Theorems.hex_c9.hex_36.Thm_MarkovProcess_Measure_map_denseRestriction_injective
import Theorems.hex_72.hex_5e.Thm_MarkovProcess_SubMarkovKernelSemigroup_IsConservative_continuousPathTrajectory_map_denseRestriction_map_restrict
import Theorems.hex_60.hex_1e.Thm_MarkovProcess_SubMarkovKernelSemigroup_IsConservative_norm_integral_map_finiteSetKernel_pullbackPhysicalSet_le
import Theorems.hex_13.hex_e1.Thm_MarkovProcess_tendsto_integral_continuousPath_finiteDenseEvaluation_shift

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/


/-!
# Event-restricted deterministic restart for the Feller trajectory

The canonical continuous trajectory of a conservative Feller kernel semigroup restarts after
restriction to an event in the deterministic-time canonical filtration. The proof approaches the
time strictly from above by dense times, identifies every finite dense future marginal by compact
tests, and then uses measure identification on dense restrictions.

The time here is deterministic. The strong Markov property at a finite stopping time is in
`Trajectory/FellerStoppingRestart.lean`.
-/

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal CompactlySupported ZeroAtInfty

namespace MarkovProcess.SubMarkovKernelSemigroup
noncomputable section
open IsConservative

variable {alpha : Type*} [MetricSpace alpha] [CompleteSpace alpha]
  [MeasurableSpace alpha] [BorelSpace alpha] [SecondCountableTopology alpha]
  [LocallyCompactSpace alpha] [StandardBorelSpace alpha] [Nonempty alpha]

omit [CompleteSpace alpha] [LocallyCompactSpace alpha] [StandardBorelSpace alpha]
  [Nonempty alpha] in
private theorem map_denseRestriction_restrict_integral
    (nu : Measure (ContinuousPath alpha)) (J : Finset DenseTime)
    (f : C_c(J → alpha, ℝ)) :
    ∫ z, f z ∂((nu.map ContinuousPath.denseRestriction).map J.restrict) =
      ∫ omega, f (J.restrict (ContinuousPath.denseRestriction omega)) ∂nu := by
  have hdense := ContinuousPath.measurable_denseRestriction (alpha := alpha)
  have hrestrict := Finset.measurable_restrict (X := fun _ ↦ alpha) J
  rw [Measure.map_map hrestrict hdense]
  exact integral_map (hrestrict.comp hdense).aemeasurable
    f.continuous.stronglyMeasurable.aestronglyMeasurable

private theorem composed_denseRestriction_integral
    (P : SubMarkovKernelSemigroup alpha) (hP : P.IsConservative)
    (default : ContinuousPath alpha)
    (hK : ∀ x, ∃ p q gamma : ℝ, ∃ M : ℝ≥0,
      IsKolmogorovProcess (fun r omega ↦ omega r)
          (denseTimeTrajectory P hP DenseTime.enumeration
            DenseTime.castOrderEmbedding.toEmbedding x) p q M ∧
        0 < gamma ∧ gamma < (q - 1) / p)
    (mu : Measure (ContinuousPath alpha)) [IsFiniteMeasure mu]
    (r : NNReal) (J : Finset DenseTime) (f : C_c(J → alpha, ℝ)) :
    ∫ z, f z ∂(((Kernel.comap (continuousPathTrajectory P hP default)
          (ContinuousPath.coordinateProcess (alpha := alpha) r)
          (ContinuousPath.measurable_coordinateProcess r) ∘ₘ mu).map
        ContinuousPath.denseRestriction).map J.restrict) =
      MeasureTheory.integral mu (fun omega ↦
        MeasureTheory.integral
          (((finiteSetKernel P (denseTimePhysicalSet J)).map
            (DenseTimePath.pullbackPhysicalSet J)) (omega r)) f) := by
  let Q := continuousPathTrajectory P hP default
  let KJ := (finiteSetKernel P (denseTimePhysicalSet J)).map
    (DenseTimePath.pullbackPhysicalSet J)
  have heval := ContinuousPath.measurable_coordinateProcess (alpha := alpha) r
  have hdense := ContinuousPath.measurable_denseRestriction (alpha := alpha)
  have hrestrict := Finset.measurable_restrict (X := fun _ ↦ alpha) J
  have hQJ : (Q.map ContinuousPath.denseRestriction).map J.restrict = KJ := by
    exact IsConservative.continuousPathTrajectory_map_denseRestriction_map_restrict
      P hP default hK J
  have hkernel :
      ((Kernel.comap Q (ContinuousPath.coordinateProcess r) heval).map
          ContinuousPath.denseRestriction).map J.restrict =
        Kernel.comap KJ (ContinuousPath.coordinateProcess r) heval := by
    rw [← Kernel.comap_map_comm Q heval hdense,
      ← Kernel.comap_map_comm (Q.map ContinuousPath.denseRestriction) heval hrestrict,
      hQJ]
  have hmeasure :
      (((Kernel.comap Q (ContinuousPath.coordinateProcess r) heval ∘ₘ mu).map
          ContinuousPath.denseRestriction).map J.restrict) =
        Kernel.comap KJ (ContinuousPath.coordinateProcess r) heval ∘ₘ mu := by
    rw [Measure.map_comp mu _ hdense, Measure.map_comp mu _ hrestrict, hkernel]
  rw [hmeasure, Measure.comp_eq_comp_const_apply]
  let : IsMarkovKernel KJ := by
    dsimp only [KJ]
    let : IsMarkovKernel (finiteSetKernel P (denseTimePhysicalSet J)) :=
      hP.isMarkovKernel_finiteSetKernel P (denseTimePhysicalSet J)
    exact Kernel.IsMarkovKernel.map _ (DenseTimePath.measurable_pullbackPhysicalSet J)
  let : IsMarkovKernel
      (Kernel.comap KJ (ContinuousPath.coordinateProcess r) heval) := inferInstance
  let : IsFiniteMeasure
      ((Kernel.comap KJ (ContinuousPath.coordinateProcess r) heval ∘ₘ mu)) := inferInstance
  have hfint : Integrable f
      (Kernel.comap KJ (ContinuousPath.coordinateProcess r) heval ∘ₘ mu) :=
    f.integrable
  rw [Measure.comp_eq_comp_const_apply] at hfint
  have hi := Kernel.integral_comp hfint
  simpa only [Kernel.const_apply, Kernel.comap_apply, ContinuousPath.coordinateProcess_apply,
    Q, KJ] using hi



end
end MarkovProcess.SubMarkovKernelSemigroup


open MarkovProcess
open MarkovProcess.SubMarkovKernelSemigroup
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/


/-!
# Event-restricted deterministic restart for the Feller trajectory

The canonical continuous trajectory of a conservative Feller kernel semigroup restarts after
restriction to an event in the deterministic-time canonical filtration. The proof approaches the
time strictly from above by dense times, identifies every finite dense future marginal by compact
tests, and then uses measure identification on dense restrictions.

The time here is deterministic. The strong Markov property at a finite stopping time is in
`Trajectory/FellerStoppingRestart.lean`.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal CompactlySupported ZeroAtInfty

open IsConservative

variable {alpha : Type*} [MetricSpace alpha] [CompleteSpace alpha]
  [MeasurableSpace alpha] [BorelSpace alpha] [SecondCountableTopology alpha]
  [LocallyCompactSpace alpha] [StandardBorelSpace alpha] [Nonempty alpha]





namespace MarkovProcess.SubMarkovKernelSemigroup.IsFellerKernelSemigroup

end MarkovProcess.SubMarkovKernelSemigroup.IsFellerKernelSemigroup
open MarkovProcess.SubMarkovKernelSemigroup.IsFellerKernelSemigroup
theorem solution
    (P : SubMarkovKernelSemigroup alpha) (hFeller : P.IsFellerKernelSemigroup)
    (hP : P.IsConservative) (default : ContinuousPath alpha)
    (hK : ∀ x, ∃ p q gamma : ℝ, ∃ M : ℝ≥0,
      IsKolmogorovProcess (fun r omega ↦ omega r)
          (denseTimeTrajectory P hP DenseTime.enumeration
            DenseTime.castOrderEmbedding.toEmbedding x) p q M ∧
        0 < gamma ∧ gamma < (q - 1) / p)
    (x : alpha) (s : NNReal) :
    ∀ A : Set (ContinuousPath alpha),
      MeasurableSet[ContinuousPath.canonicalFiltration (alpha := alpha) s] A →
        ((((continuousPathTrajectory P hP default) x).restrict A).map
            (ContinuousPath.shift s)) =
          Kernel.comap (continuousPathTrajectory P hP default)
              (ContinuousPath.coordinateProcess (alpha := alpha) s)
              (ContinuousPath.measurable_coordinateProcess s) ∘ₘ
            (((continuousPathTrajectory P hP default) x).restrict A) := by
  intro A hA
  let Q := continuousPathTrajectory P hP default
  let mu := (Q x).restrict A
  obtain ⟨q, _, hqAbove, hq⟩ := exists_denseTime_seq_strictAnti_tendsto s
  have hAq (n : ℕ) : MeasurableSet[ContinuousPath.canonicalFiltration (alpha := alpha)
      (DenseTime.castOrderEmbedding (q n))] A :=
    (ContinuousPath.canonicalFiltration (alpha := alpha)).mono
      (le_of_lt (hqAbove n)) A hA
  have hr (n : ℕ) :
      mu.map (ContinuousPath.shift (DenseTime.castOrderEmbedding (q n))) =
        Kernel.comap Q (ContinuousPath.coordinateProcess (alpha := alpha)
          (DenseTime.castOrderEmbedding (q n)))
          (ContinuousPath.measurable_coordinateProcess
            (DenseTime.castOrderEmbedding (q n))) ∘ₘ mu := by
    exact continuousPathTrajectory_restrict_map_shift_denseTime
      P hP default hK x (q n) A (hAq n)
  apply MarkovProcess.Measure.map_denseRestriction_injective
  apply MarkovProcess.Measure.eq_of_map_finiteRestriction_eq
  intro J
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let L : Kernel alpha (J → alpha) :=
    (finiteSetKernel P (denseTimePhysicalSet J)).map
      (DenseTimePath.pullbackPhysicalSet J)
  let g : alpha → ℝ := fun y ↦ ∫ z, f z ∂L y
  have hg_cont : Continuous g := by
    exact hFeller.continuous_integral_map_finiteSetKernel_pullbackPhysicalSet hP J f
  let C := ‖PositiveC0OperatorMeasure.compactlySupportedToC0LinearMap f‖
  have hg_bound (y : alpha) : ‖g y‖ ≤ C := by
    exact hP.norm_integral_map_finiteSetKernel_pullbackPhysicalSet_le J f y
  have hright := tendsto_integral_continuousPath_eval_of_tendsto
    mu s q hq g hg_cont C hg_bound
  have hleft := tendsto_integral_continuousPath_finiteDenseEvaluation_shift
    mu s q hq J f
  have heq (n : ℕ) :
      (∫ omega, f (fun j : J ↦ omega
          (DenseTime.castOrderEmbedding (q n) + DenseTime.castOrderEmbedding j)) ∂mu) =
        ∫ omega, g (omega (DenseTime.castOrderEmbedding (q n))) ∂mu := by
    have hm := congrArg (fun rho : Measure (ContinuousPath alpha) ↦
      (rho.map ContinuousPath.denseRestriction).map J.restrict) (hr n)
    have hi := congrArg (fun rho : Measure (J → alpha) ↦ ∫ z, f z ∂rho) hm
    rw [map_denseRestriction_restrict_integral,
      composed_denseRestriction_integral P hP default hK] at hi
    have htest : StronglyMeasurable (fun omega : ContinuousPath alpha ↦
        f (J.restrict (ContinuousPath.denseRestriction omega))) :=
      (f.continuous.comp (ContinuousPath.continuous_finiteEvaluation
        (fun j : J ↦ DenseTime.castOrderEmbedding j))).stronglyMeasurable
    rw [integral_map
      (ContinuousPath.measurable_shift_fixed
        (DenseTime.castOrderEmbedding (q n))).aemeasurable
      htest.aestronglyMeasurable] at hi
    simpa only [g, L, ContinuousPath.denseRestriction_apply,
      ContinuousPath.shift_apply] using! hi
  have hlimits :
      (∫ omega, f (fun j : J ↦ omega (s + DenseTime.castOrderEmbedding j)) ∂mu) =
        ∫ omega, g (omega s) ∂mu :=
    tendsto_nhds_unique hleft (by simpa only [heq] using hright)
  rw [map_denseRestriction_restrict_integral,
    composed_denseRestriction_integral P hP default hK]
  have htest : StronglyMeasurable (fun omega : ContinuousPath alpha ↦
      f (J.restrict (ContinuousPath.denseRestriction omega))) :=
    (f.continuous.comp (ContinuousPath.continuous_finiteEvaluation
      (fun j : J ↦ DenseTime.castOrderEmbedding j))).stronglyMeasurable
  rw [integral_map (ContinuousPath.measurable_shift_fixed s).aemeasurable
    htest.aestronglyMeasurable]
  simpa only [ContinuousPath.denseRestriction_apply,
    ContinuousPath.shift_apply] using! hlimits
