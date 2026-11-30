-- Prove2me | solution 1 for MarkovProcess.ae_exitTime_eq_top_minimalC0Resolvent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-31T11:35:40.985387+00:00
-- url     : https://prove2.me/submissions/2e1e11c0-9237-40c1-a678-528d1e704e5a

import Definitions.hex_c2.hex_5d.Def_MarkovProcess_V3H_Kernel_OnePointKilled_a181fa20
import Definitions.hex_70.hex_83.Def_MarkovProcess_V3H_Killed_GluingC0_186c1e9f
import Definitions.hex_2f.hex_16.Def_MarkovProcess_V3H_Killed_GluingLocal_6bd3d344
import Definitions.hex_66.hex_66.Def_MarkovProcess_V3H_Killed_GluingMeasure_1a481231
import Definitions.hex_9e.hex_18.Def_MarkovProcess_V3H_Killed_GluingPotential_fe882cb0
import Definitions.hex_03.hex_c0.Def_MarkovProcess_V3H_Killed_GluingRealResolvent_55a9f996
import Definitions.hex_9d.hex_75.Def_MarkovProcess_V3H_Killed_GluingTransfer_c0e8ad8d
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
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
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.GiryMonad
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
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Kolmogorov
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UrysohnsLemma
import Theorems.hex_ad.hex_5b.Thm_MarkovProcess_PositiveC0ContractiveResolvent_OnePointRegular_ae_exitTime_eq_top
import Theorems.hex_76.hex_8a.Thm_MarkovProcess_kernelResolvent_minimalC0Resolvent

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# The supremum resolvent as a positive `C₀`-contractive resolvent

The supremum resolvent of a family of local resolvents acts on bounded measurable observables.
Two properties of its action on `C₀` are analytic and are hypotheses here: that the value on an
observable vanishing at infinity is again continuous and vanishing at infinity, supplied as a map
`T` together with the identification `hT` of its values, and that the range of `T` is dense.
Additivity, real homogeneity, the operator bound `1 / lam`, positivity and the resolvent identity
are then proved from the extended-real theory, and assemble the supremum resolvent into a
`PositiveC0ContractiveResolvent` (`minimalC0Resolvent`).

The semigroup which that resolvent generates is represented by a sub-Markov kernel semigroup, and
its kernel resolvent is the supremum resolvent again, on every nonnegative measurable observable
(`kernelResolvent_minimalC0Resolvent`): the two potential measures agree on continuous
observables vanishing at infinity, hence everywhere.

If in addition the shift times the supremum resolvent of the constant observable one is one, the
represented semigroup loses no mass (`isConservative_kernelSemigroup_minimalC0Resolvent`), and
the compactified process started at any point almost surely never reaches the added point
(`ae_exitTime_eq_top_minimalC0Resolvent`).  No kernel into the continuous paths of the state
space is produced from that statement.
-/

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ZeroAtInfty

noncomputable section

namespace MarkovProcess

variable {alpha : Type*} [MetricSpace alpha] [LocallyCompactSpace alpha]
  [SecondCountableTopology alpha] [MeasurableSpace alpha] [BorelSpace alpha]
  {X : ℕ → Type*} [∀ m, MetricSpace (X m)] [∀ m, LocallyCompactSpace (X m)]
  [∀ m, SecondCountableTopology (X m)] [∀ m, MeasurableSpace (X m)] [∀ m, BorelSpace (X m)]

variable (R : ∀ m, PositiveC0ContractiveResolvent (X m)) (emb : ∀ m, X m → alpha)



section Operator

variable (T : Semigroup.PositiveShift → C₀(alpha, ℝ) → C₀(alpha, ℝ))









end Operator

section Identification

variable (T : Semigroup.PositiveShift → C₀(alpha, ℝ) → C₀(alpha, ℝ))
  (hemb : ∀ m, MeasurableEmbedding (emb m))
  (hmono : ∀ nu > 0, ∀ {h : alpha → ℝ≥0∞}, Measurable h → ∀ y,
    Monotone fun m ↦ localResolvent R emb m nu h y)
  (hT : ∀ (nu : Semigroup.PositiveShift) (f : C₀(alpha, ℝ)) (x : alpha),
    T nu f x = minimalResolventReal R emb (nu : ℝ) (fun y ↦ f y) x)
  (hdense : ∀ nu, DenseRange (T nu))





end Identification

section Conservativity

variable (T : Semigroup.PositiveShift → C₀(alpha, ℝ) → C₀(alpha, ℝ))
  (hemb : ∀ m, MeasurableEmbedding (emb m))
  (hmono : ∀ nu > 0, ∀ {h : alpha → ℝ≥0∞}, Measurable h → ∀ y,
    Monotone fun m ↦ localResolvent R emb m nu h y)
  (hT : ∀ (nu : Semigroup.PositiveShift) (f : C₀(alpha, ℝ)) (x : alpha),
    T nu f x = minimalResolventReal R emb (nu : ℝ) (fun y ↦ f y) x)
  (hdense : ∀ nu, DenseRange (T nu))





end Conservativity

end MarkovProcess


open MarkovProcess
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# The supremum resolvent as a positive `C₀`-contractive resolvent

The supremum resolvent of a family of local resolvents acts on bounded measurable observables.
Two properties of its action on `C₀` are analytic and are hypotheses here: that the value on an
observable vanishing at infinity is again continuous and vanishing at infinity, supplied as a map
`T` together with the identification `hT` of its values, and that the range of `T` is dense.
Additivity, real homogeneity, the operator bound `1 / lam`, positivity and the resolvent identity
are then proved from the extended-real theory, and assemble the supremum resolvent into a
`PositiveC0ContractiveResolvent` (`minimalC0Resolvent`).

The semigroup which that resolvent generates is represented by a sub-Markov kernel semigroup, and
its kernel resolvent is the supremum resolvent again, on every nonnegative measurable observable
(`kernelResolvent_minimalC0Resolvent`): the two potential measures agree on continuous
observables vanishing at infinity, hence everywhere.

If in addition the shift times the supremum resolvent of the constant observable one is one, the
represented semigroup loses no mass (`isConservative_kernelSemigroup_minimalC0Resolvent`), and
the compactified process started at any point almost surely never reaches the added point
(`ae_exitTime_eq_top_minimalC0Resolvent`).  No kernel into the continuous paths of the state
space is produced from that statement.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ZeroAtInfty



variable {alpha : Type*} [MetricSpace alpha] [LocallyCompactSpace alpha]
  [SecondCountableTopology alpha] [MeasurableSpace alpha] [BorelSpace alpha]
  {X : ℕ → Type*} [∀ m, MetricSpace (X m)] [∀ m, LocallyCompactSpace (X m)]
  [∀ m, SecondCountableTopology (X m)] [∀ m, MeasurableSpace (X m)] [∀ m, BorelSpace (X m)]

variable (R : ∀ m, PositiveC0ContractiveResolvent (X m)) (emb : ∀ m, X m → alpha)






variable (T : Semigroup.PositiveShift → C₀(alpha, ℝ) → C₀(alpha, ℝ))
  (hemb : ∀ m, MeasurableEmbedding (emb m))
  (hmono : ∀ nu > 0, ∀ {h : alpha → ℝ≥0∞}, Measurable h → ∀ y,
    Monotone fun m ↦ localResolvent R emb m nu h y)
  (hT : ∀ (nu : Semigroup.PositiveShift) (f : C₀(alpha, ℝ)) (x : alpha),
    T nu f x = minimalResolventReal R emb (nu : ℝ) (fun y ↦ f y) x)
  (hdense : ∀ nu, DenseRange (T nu))



namespace MarkovProcess

end MarkovProcess
open MarkovProcess
theorem solution
    (hreg : (minimalC0Resolvent R emb T hemb hmono hT hdense).OnePointRegular) {lam : ℝ}
    (hlam : 0 < lam)
    (hone : ∀ x, ENNReal.ofReal lam * minimalResolvent R emb lam (fun _ ↦ 1) x = 1)
    (x : alpha) :
    letI := hreg.metricSpace
    letI := hreg.completeSpace
    ∀ᵐ omega ∂SubMarkovKernelSemigroup.IsConservative.continuousProcess
        (minimalC0Resolvent R emb T hemb hmono hT hdense).onePointKernelSemigroup
        (minimalC0Resolvent R emb T hemb hmono hT
          hdense).isConservative_onePointKernelSemigroup (x : OnePoint alpha),
      ContinuousPath.exitTime (Set.range ((↑) : alpha → OnePoint alpha)) omega = ⊤ := by
  refine hreg.ae_exitTime_eq_top hlam x ?_
  rw [kernelResolvent_minimalC0Resolvent R emb T hemb hmono hT hdense hlam measurable_const x]
  exact hone x
