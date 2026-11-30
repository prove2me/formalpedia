-- Prove2me | solution 1 for OAI.ExactDerandomization.Umbra.TrustQ.terrarium
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T16:52:57.511781+00:00
-- url     : https://prove2.me/submissions/72ed09f0-03bc-49a9-a070-f8710d6971ad

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Center
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Subsemigroup.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Algebra.GroupWithZero.Action.Prod
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Algebra.Order.Sub.Defs
import Mathlib.Algebra.Order.Sub.Unbundled.Basic
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Subsemiring.Defs
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.NonUnitalSubalgebra
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Rat
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.StarRingHom
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.Unitization
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Completion
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Countable.Defs
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.Operations
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Field
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Set.Operations
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Data.Set.Piecewise
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.IsEmpty.Basic
import Mathlib.Logic.IsEmpty.Defs
import Mathlib.Logic.Nontrivial.Defs
import Mathlib.Logic.Relation
import Mathlib.Logic.Unique
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Order.Lattice
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.MinMax
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.Monotone.Defs
import Mathlib.Order.Nat
import Mathlib.Order.Notation
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.NonUnitalSubring.Defs
import Mathlib.RingTheory.NonUnitalSubsemiring.Defs
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.CancelDenoms.Core
import Mathlib.Tactic.FieldSimp.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.Linarith.Preprocessing
import Mathlib.Tactic.LinearCombination.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum.Eq
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.Common
import Mathlib.Tactic.Ring.Compare
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.GroupCompletion
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Star
import Mathlib.Topology.Algebra.Star.Real
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Topology.Bases
import Mathlib.Topology.Basic
import Mathlib.Topology.Closure
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Constructions
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Completion
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.UniformSpace.Real
import Definitions.hex_43.hex_b7.Def_ExactDerandomization
import Definitions.hex_66.hex_2e.Def_OAIQ527L000

section
-- module Solutions.OAIQ527.Logspace_AffineSampling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Finite averages, affine spectral gaps, and fourth-moment sampling estimates.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-!
Scalar cutoffs. Piecewise using only arithmetic and min/max. We
use fourth moments (instead of eighth), hence fourth-root flatness.
-/
namespace ExactDerandomization.Analysis
noncomputable section

lemma unit_mem (x) : in01 (smooth x) := by unfold in01 smooth; grind

lemma unit_ic : Ic 1 smooth := by intro x y h; unfold smooth; grind

lemma exp4inc {x y : ℝ} (hx : in01 x) (hy : in01 y) (h : x≤y) :
    x^4 ≤ y^4 ∧ y^4-x^4≤4*(y-x) := by
  have hv : y-x≥0 := by linarith
  refine ⟨pow_le_pow_left₀ hx.1 h _,?_⟩
  have H : y^3+y^2*x+y*x^2+x^3≤4 := calc
    _ ≤ (1:ℝ)^3+1^2*1+1*1^2+1^3 := by obtain ⟨_,_⟩:=hx; obtain ⟨_,_⟩:=hy; gcongr
    _ = _ := by norm_num
  nlinarith [mul_le_mul_of_nonneg_right H hv]

lemma icUnitFour : Ic 4 (fun x=>smooth x^4) := by
  intro x y h
  obtain ⟨e,t⟩ := unit_ic x y h
  obtain ⟨s,r⟩ := exp4inc (unit_mem x) (unit_mem y) e
  exact ⟨s,by dsimp <;> linarith⟩

lemma fade_low {x : ℝ} (h : x≤1/2) : fade x=(smooth (2*x)^4)/2 := by
  have hg : 1≤2*(1-x) := by linarith
  have ht : smooth (2*(1-x))=1 := by unfold smooth; grind
  unfold fade; rw [ht]; ring
lemma fade_symm (x : ℝ) : fade (1-x) = 1-fade x := by
  simp only [fade,sub_sub_cancel]
  ring

lemma fade_ic : Ic 8 fade := by
  intro x y e
  obtain ⟨h1,h2⟩ := icUnitFour (2*x) (2*y) (by linarith)
  obtain ⟨h3,h4⟩ := icUnitFour (2*(1-y)) (2*(1-x)) (by linarith)
  dsimp at *; unfold fade; constructor <;> linarith
lemma fade_bot {x : ℝ} (h : x≤0) : fade x=0 := by
  rw [fade_low (by linarith)]
  have e : 2*x≤0 := by linarith
  simp [smooth,e]
lemma fade_top {x : ℝ} (h : 1≤x) : fade x=1 := by
  have := fade_symm x
  rw [fade_bot (by linarith)] at this; linarith
lemma fade_mem (x) : in01 (fade x) := by
  rcases le_total x 0 with h|h
  · simp [fade_bot h,in01]
  rcases le_total 1 x with e|e
  · simp [fade_top e,in01]
  constructor
  · simpa only [fade_bot (le_refl _)] using (fade_ic 0 x h).1
  · simpa only [fade_top (le_refl _)] using (fade_ic x 1 e).1

lemma rising_bot {a b x : ℝ} (h:a<b) (e:x≤a) : rising a b x=0 :=
  fade_bot (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 e) (sub_nonneg.2 (le_of_lt h)))
lemma rising_top {a b x : ℝ} (h:a<b) (e:b≤x) : rising a b x=1 :=
  fade_top (by apply (le_div_iff₀ (sub_pos.2 h)).mpr; linarith)
lemma rising_mem (a b x) : in01 (rising a b x) := fade_mem _

end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Finset
variable {α : Type}

lemma rank_nn (s : Finset α) (f : Vals α) (K) : 0≤ rank s f K :=
   Finset.le_max' _ _ (rkSet_zero s f K)

lemma rank_gt {s : Finset α} {f : Vals α} {K v} (h : 0≤v) :
     v < rank s f K ↔ K < (s.filter (fun i=> v<f i)).card := by
   classical
   let r:=rank s f K
   constructor
   · intro h1
     have he := rank_member s f K
     rw [rkSet,Finset.mem_insert] at he
     rcases he with e|e
     · linarith
     · apply lt_of_lt_of_le (Finset.mem_filter.mp e).2
       apply Finset.card_le_card
       intro i hi
       obtain ⟨e,h⟩ := Finset.mem_filter.1 hi
       exact Finset.mem_filter.mpr ⟨e,lt_of_lt_of_le h1 h⟩
   · intro he
     let u := s.filter (fun i=> v<f i)
     have e : u.Nonempty := card_pos.mp (lt_of_le_of_lt K.zero_le he)
     let m:=(u.image f).min' (e.image _)
     obtain ⟨i,hi,rfl'⟩ : ∃ i∈u, f i=m := mem_image.mp (min'_mem _ _)
     have hm (i) (h : i∈u) : m ≤ f i := min'_le _ _ (mem_image_of_mem _ h)
     obtain ⟨hi,hg⟩ := mem_filter.mp hi
     rw [rfl'] at hg
     refine lt_of_lt_of_le hg (le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ?_)))
     refine ⟨mem_image.2 ⟨i,hi,rfl'⟩, lt_of_lt_of_le he (card_le_card ?_)⟩
     intro j hj; exact mem_filter.2 ⟨(mem_filter.1 hj).1,hm j hj⟩

lemma rank_ge {s : Finset α} {f : Vals α} {K v} (h : 0<v) :
     v ≤ rank s f K ↔ K < (s.filter (fun i=> v≤f i)).card := by
   classical
   constructor
   · intro e
     have he := rank_member s f K
     rw [rkSet,mem_insert] at he
     rcases he with he|he
     · linarith
     apply lt_of_lt_of_le (mem_filter.1 he).2 (card_le_card ?_)
     intro i hi
     obtain ⟨hi,hk⟩ := mem_filter.mp hi
     exact mem_filter.2 ⟨hi,e.trans hk⟩
   · intro he
     let u:=s.filter (fun i=>v≤f i)
     have e : u.Nonempty := card_pos.mp (lt_of_le_of_lt K.zero_le he)
     let m:=(u.image f).min' (e.image _)
     obtain ⟨i,hi,rfl'⟩ : ∃ i∈u, f i=m := mem_image.mp (min'_mem _ _)
     have hm (i) (h : i∈u) : m ≤ f i := min'_le _ _ (mem_image_of_mem _ h)
     obtain ⟨hi,hg⟩ := mem_filter.mp hi
     rw [rfl'] at hg
     refine hg.trans (le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ?_)))
     refine ⟨mem_image.2 ⟨i,hi,rfl'⟩, lt_of_lt_of_le he (card_le_card ?_)⟩
     intro j hj; exact mem_filter.2 ⟨(mem_filter.1 hj).1,hm j hj⟩

lemma rank_le {s : Finset α} {f : Vals α} {K v} (h : 0≤v) (e : ∀ i∈s, f i≤v) :
    rank s f K ≤ v := by
  classical
  by_contra! H
  have hk := (rank_gt h).1 H
  have he : (s.filter fun i=>v<f i).Nonempty := card_pos.mp (lt_of_le_of_lt K.zero_le hk)
  obtain ⟨i,hi⟩ := he
  exact (not_lt_of_ge (e i (mem_filter.1 hi).1)) (mem_filter.1 hi).2

lemma rank_compare {s : Finset α} {f g : Vals α} {K c} (h : 0 ≤ c)
    (e : ∀ i∈s, f i - g i ≤ c) : rank s f K-rank s g K ≤ c := by
  by_contra! hs
  have ht := rank_nn s g K
  have h0 : 0 ≤ c+rank s g K := by linarith
  have hv := (@rank_gt _ s f K _ h0).mp (by linarith)
  apply (lt_irrefl (rank s g K))
  apply (rank_gt ht).mpr
  apply lt_of_lt_of_le hv (card_le_card ?_)
  intro i hi; obtain ⟨hi,hx⟩ := mem_filter.1 hi
  exact mem_filter.2 ⟨hi,by linarith [e i hi]⟩

lemma rank_lip {s : Finset α} {f g : Vals α} {K c} (h : 0 ≤ c)
    (e : ∀ i∈s, |f i - g i| ≤ c) : |rank s f K-rank s g K| ≤ c := by
  rw [abs_le']; constructor
  · exact rank_compare h (fun i hi=> (abs_le'.mp (e i hi)).1)
  · rw [neg_sub]; exact rank_compare h fun i hi=> by have := (abs_le'.mp (e i hi)).2; linarith

end
end ExactDerandomization.Analysis

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ProbabilityHierarchy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Strictly forward substochastic matrices and the hierarchy of probability rewards.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization
noncomputable section
namespace Hie
open Analysis Finset

variable (n : ℕ) [Fact n.Prime]

lemma gamma_mem (t) : in01 (gamma t) := by
  obtain ⟨e,h⟩ := rising_mem (1/2) (4/5) t
  unfold in01 gamma; constructor <;> linarith
lemma gamma_full {x} (h:x≤1/2) : gamma x=1 := by rw [gamma,rising_bot (by norm_num) h]; simp
end Hie
end
end ExactDerandomization

end

section

namespace ExactDerandomization.Hie
noncomputable section
open Analysis Finset

lemma repr_copy {M x} {S:Domain} (h:x∈copyZone M S) :
    ∃ y∈S,∃ j<M, x=radix M y j := by
  obtain ⟨⟨y,j⟩,e,rfl⟩:=mem_image.1 h
  exact ⟨y,(mem_product.1 e).1,j,mem_range.1 (mem_product.1 e).2,rfl⟩
end
end ExactDerandomization.Hie

end

section

namespace ExactDerandomization.Hie
noncomputable section
open Analysis Finset

namespace Prize

variable (n : ℕ) [Fact n.Prime]

lemma par (H : Prize) (k) : (H.iterate n k).P.p=H.P.p := by
  induction k with
  | zero=>rfl
  | succ k ih=>exact ih

end Prize
end
end ExactDerandomization.Hie

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ProbabilityAtoms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Rank cutoffs, bounded row atoms, and their Lipschitz estimates.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

lemma rate0 : rate 0=1 := by norm_num [rate]

end
end ExactDerandomization.At

end

section

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

lemma shutoff_mem (x) : in01 (shutoff x) := by
  obtain ⟨h,e⟩:=rising_mem (1/4) (1/2) x
  unfold shutoff in01; constructor <;> linarith
lemma shutoff_zero {x} (h:1/2≤x) : shutoff x=0 := by
  unfold shutoff; rw [rising_top (by norm_num) h]; norm_num

namespace Grid

variable (t : Grid) (g : ℕ → Blob)

lemma incG_bounds (y) : in01 (t.incG g y) := by
  unfold incG; split
  · apply shutoff_mem
  · unfold in01; norm_num

end Grid
end
end ExactDerandomization.At

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_RecursivePrograms
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD _root_.OAI.ExactDerandomization.Relay.instWireInt
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.Reed.Board.centeral _root_.OAI.ExactDerandomization.Reed.Board.numbers _root_.OAI.ExactDerandomization.Sub.decname
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Measured stack encodings and the realization of recursive programs with simultaneous space bounds.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! Measured encodings. `cord` appends with overhead on just the new
piece, not the previously suspended stack. -/
namespace ExactDerandomization.Relay
open Counter

lemma lb_one : lb 1=1 := rfl

end ExactDerandomization.Relay

end

section

namespace ExactDerandomization.Relay
open Counter

export Wire (enc dec)

end ExactDerandomization.Relay

end

section

/-! A local recipe layer, with spans accounting for numerical clock difference.
The allowance gap pays for both immediate structural information and any
overshoot in requested precision. -/
namespace ExactDerandomization.Relay
open Counter

lemma movespan {c d t j h e : ℕ} (u:span c d t j h) (hh:d ≤ e) :
    span c e t j h:= u.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hh) _)

namespace Lot
variable (l:Lot)

lemma Mane.spots {l c b d q p a y} (h:Mane l c b d q p a y) : l.state c b a ∧ l.state c b y:=
   by induction h <;> grind

lemma Mane.mono {l c b d q p a y} (h:Mane l c b d q p a y) {D}
   (he:c ≤ D) (hp:1 ≤ c) :
     Mane l D b d q p a y := by
   have hs {v:Site} (e:l.state c b v) : l.state D b v:=⟨e.1,span_mono e.2 he hp⟩
   have ht {v t} (e:l.jump c b d v t) : l.jump D b d v t:=⟨e.1,span_mono e.2 he hp⟩
   induction h
   · apply Mane.edit (by assumption) (hs ‹_›) (hs ‹_›)
   · rename_i q' e f _ _ _ g
     exact .toss e f (hs ‹_›) (hs ‹_›) (ht ‹_›) g
   · exact .seq (by assumption) (by assumption)
   · exact .yes (by assumption) (by assumption)
   · exact .no (by assumption) (by assumption)
   · exact .more (by assumption) (by assumption) (by assumption)
   · exact .stop (by assumption) (hs ‹_›)

theorem Mane.issue {l c b d q p a y} (h:Mane l c b d q p a y) (hb:b=l.book q) (hu:q≤l.F.limit)
   (ht : ∀ x, l.F.meter x=charge c (l.book x).w (l.book x).t) :
     Boots l.x l.F l.P q p a y:= by
   have hs {v:Site} (e:l.state c b v) : l.F.atm q v := by
     refine ⟨hu,e.1,?_⟩
     rw [ht q,← hb]
     obtain ⟨-,he⟩:= e; unfold span charge at *; omega
   have he {v t} (e:l.jump c b d v t) : l.F.pull q v t := by
      obtain ⟨hz,hu⟩:= e
      have hl: (b.w-(l.book t).w)+(l.book t).w=b.w:=by omega
      unfold Fare.pull; rw [ht t,ht q,← hb]; unfold span charge at *
      nlinarith [congrArg (fun w=> c*c*w) hl]
   induction h
   · exact .edit (by assumption) (hs ‹_›) (hs ‹_›)
   · rename_i q' e f _ _ _ g
     exact .toss e f (hs ‹_›) (hs ‹_›) (he ‹_›) g
   · exact .seq (by assumption) (by assumption)
   · exact .yes (by assumption) (by assumption)
   · exact .no (by assumption) (by assumption)
   · exact .more (by assumption) (by assumption) (by assumption)
   · exact .lend (by assumption) (hs ‹_›)

end Lot

lemma marked (o h) : mark (enc (o,(h:ℕ)))=o := by simp [mark]
lemma unseats0 (o h) : unseat (enc ((o:ℕ),h))=(h:ℕ) :=by simp [unseat]
lemma holdcap {c C g o} {a : ℕ} {d t j k : ℕ}
   (h:span C d j k (lb a+1)) (e:span c d t j (lb o+1))
   (hh:2*c+C≤g) (hc:1≤ c) (hx:1≤ C) :
     span g d t k (lb (enc (o,a))+1) := by
   have h1:=lax h (m:=1) (show 1*C≤g by omega) hx
   have h2:=lax e (m:=2) (show 2*c≤g by omega) hc
   have he : lb (enc (o,a)) ≤2*lb o+lb a+2:=measure_pair o a
   have hl:= Nat.mul_le_mul_left (g*d) (show C+c≤g by omega)
   unfold span
   nlinarith

namespace Cog
variable (f:Cub Slip ℕ)

lemma hitmark {x q o r} (h:f.f x (q,o)=r) (a:Site) :
     locate f x (q,hold o a)=(r,a):=by simp [locate,hold,marked,unseats0,h]

lemma focus_word {l c w j d r p a y} (h:Lot.Mane l c ⟨w,j⟩ d r p a y)
    {C g o t q} (he:f.f l.x (q,o)=r)
    (hr:span C d t j (lb o+1))
    (hf:d≤w) (hz:2*C+c≤g) (hc:1≤ c) (hu:1≤ C) :
    Lot.Mane l g ⟨w,t⟩ d q (focus f p) (hold o a) (hold o y):= by
   have ha {a : Site} (h:l.state c ⟨w,j⟩ a) : l.state g ⟨w,t⟩ (hold o a):=
      ⟨h.1, holdcap h.2 (movespan hr hf) hz hu hc⟩
   have hs {a q} (h:l.jump c ⟨w,j⟩ d a q) : l.jump g ⟨w,t⟩ d (enc (o,a)) q := by
      refine ⟨h.1,holdcap h.2 (movespan hr ?_) hz hu hc⟩
      have hp :(l.book q).w+d ≤ w:=h.1; dsimp only; omega
   induction h
   · rename_i e ha1 ha2
     apply Lot.Mane.edit _ (ha ha1) (ha ha2)
     simp [locate,hold,e,marked,unseats0,he]
   · rename_i q' e y1 ha1 ha2 h3 h4
     refine Lot.Mane.toss ?_ ?_ (ha ha1) (ha ha2) (hs h3) h4
     all_goals simp only [hold,marked,unseats0,he,e,y1]
   · exact .seq (by assumption) (by assumption)
   · rename_i e h ih
     refine .yes ?_ ih; simp only [guard0,hitmark f he,e]
   · rename_i e h ih
     refine .no ?_ ih; simp only [guard0,hitmark f he,e]
   · rename_i e h h' ih ih'
     refine .more ?_ ih ih'; simp only [guard0,hitmark f he,e]
   · rename_i e h; refine .stop ?_ (ha h); simp only [guard0,hitmark f he,e]

end Cog
end ExactDerandomization.Relay

end

section

namespace ExactDerandomization.Relay

variable {α β : Type} [Wire α] [Wire β]

lemma gear_at (f:PT (Lore α) Bool) (h:Kn f) (x q a c) :
   (gear f h).f x (q,Pause a c)=f x (q,a) := by simp [gear,Pause]
lemma etches (f:PT (Lore α) β) (h:Kn f) {l : Lot} {c b d q i j w}
    (hz:f l.x (q,i)=j) (hv:l.state c b (Pause i w)) (hy:l.state c b (Pause j w)) :
    Lot.Mane l c b d q (etch f h) (Pause i w) (Pause j w):=
   .edit (by simp [topNote,Pause,hz]) hv hy

end ExactDerandomization.Relay

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_DyadicArithmetic
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Fret.Seats.home _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.Reed.Board.centeral _root_.OAI.ExactDerandomization.Reed.Board.numbers _root_.OAI.ExactDerandomization.Sub.decname
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Redundant dyadic digits, signed arithmetic, and bounded-precision numerical queries.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! signed/word arithmetic -/
namespace ExactDerandomization.Relay
open Counter

variable {α} [Wire α]
lemma Zbound (x:ℤ) {k:ℕ} (h:x.natAbs < 2^k)(hs:1≤k):
    lb (enc x)≤3*k+2:=by
   have hu:lb x.toNat≤k:=modest (by omega) hs
   have hv:lb (-x).toNat≤k:=modest (by omega) hs
   have he:lb (enc x)≤2*lb x.toNat+lb (-x).toNat+2:=bead_small _ _
   omega

end ExactDerandomization.Relay

end

section

/-! Finite-horizon redundant digit contract. -/
namespace ExactDerandomization.Rill
open Relay Counter Finset

lemma safe_d {w V H} (h:Checked w V H){t}(he:t≤H): (dsign w t).natAbs≤6 := by
    have hh := abs_le.1 (h.2 t he)
    have hv : |(dsign w t:ℝ)|≤6:= by
      cases t with
      | zero=>
        simp [dsign,pow_zero] at *
        obtain ⟨ha,hb⟩:=abs_le.1 h.1
        rw [abs_le]; constructor <;>linarith
      | succ t=>
        obtain ⟨ha,hb⟩:=abs_le.1 (h.2 t (by omega)); obtain ⟨hz,hx⟩:=hh
        rw [pow_succ] at hz hx
        simp [dsign,abs_le]; constructor <;> linarith
    have hg := abs_le.1 hv; have ht: -(6:ℤ)≤dsign w t ∧ dsign w t≤ 6:=by exact_mod_cast hg
    omega
lemma slate_le (v:ℤ){k}(h:v.natAbs ≤ k) : enc v≤bead k k:= by
    apply bead_mono <;> omega
namespace Port
variable (p:Port)

lemma alone (hp:p.OK) (t c:ℕ) {x} (_:1 ≤ c)(h:lb x+1 ≤ c*c) :
   p.l.state c ⟨p.w,t⟩ (p.s x):=by
   refine ⟨hp.2.2,?_⟩
   have hu : 1≤p.w:=hp.1.trans_le hp.2.1
   unfold span; dsimp only <;> nlinarith [Nat.mul_le_mul_left (c*c) hu]

lemma stale (hp:p.OK) (t c:ℕ) (h:20 ≤ c):
   p.l.state c ⟨p.w,t⟩ (p.s 0):=p.alone hp t c (by omega) (by rw [lb_zero]; nlinarith)

end Port

lemma sumsign (w:Tape)(H:ℕ):
    ∑ i ∈ range (H+1), dsign w i*(2:ℤ)^(H-i)= w H:=by
   induction H with
   | zero=> simp [dsign]
   | succ H ih=>
      have hu :
          ∑ i∈range (H+1),dsign w i*2^(H+1-i) = w H*2:=by
         rw [← ih,sum_mul]
         apply sum_congr rfl; intro i hi
         have hh:=mem_range.1 hi
         rw [show H+1-i=H-i+1 by omega,pow_succ,mul_assoc]
      rw [sum_range_succ,hu]
      simp [dsign] <;> ring

lemma suffixes (w:Tape)(H:ℕ):
    ∑ i ∈ range (H+1), dsign w (H-i)*(2:ℤ)^i=w H:=by
    rw [← sumsign w H]
    let f(i:ℕ) := dsign w i*(2:ℤ)^(H-i)
    have he : ∑ i ∈ range (H+1), f i=∑ i∈range (H+1),f (H-i):=by

       symm; simpa using sum_range_reflect f (H+1)
    rw [show ∑ i ∈ range (H+1), dsign w i*(2:ℤ)^(H-i) =∑ i∈range (H+1),f (H-i) from he]
    apply sum_congr rfl; intro i hi; have hx:= mem_range.1 hi
    simp [f,show H-(H-i)=i by omega]
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Finset
namespace Oven
variable (p:Oven)(a:Port)

lemma bank_step (w:ℕ→Tape) (H x i:ℕ): bank w H x (i+1)= bank w H x i+(2:ℤ)^x*dsign (w i) (H-x):=
   sum_range_succ _ _

lemma ave (w:DW)(H x:ℕ)(b:Bool)(i:ℕ):
    p.perch a w H x b (i+1) = score b (p.perch a w H x b i) (dsign (w b i) (H-x)):=by
   cases b <;> simp [score,perch,plusone,chT,chF,chart,bank_step,add_assoc]

lemma enrol (w:DW)(H x q):
    hoop a.l.x (q,p.chT a w H x (p.labels a true))= p.chF a w H x 0:=rfl
lemma progress (w:DW)(H x q):
    march a.l.x (q,p.chF a w H x (p.labels a false))=p.chT a w H (x+1) 0:=by
   simp [march,chF,chT,chart,evenH,sums,bank,sum_range_succ,pow_succ]
lemma sum_data (w:ℕ→Tape) (n t:ℕ) :
    sums w n t (t+1)=∑ i∈range n,w i t:=by
    rw [sums]; unfold bank; rw [sum_comm]
    refine sum_congr rfl fun j hj=>?_
    simpa [mul_comm] using suffixes (w j) t
lemma finished (w:DW)(H):
   p.chT a w H (H+1) 0= (H+1,2^(H+1),0,
                ∑ i∈range (p.labels a true),w true i H, ∑ i ∈ range (p.labels a false),w false i H):= by
   simp [chT,chart,evenH,sum_data,bank]

namespace Thaw
variable {p a k w F T}(h:p.Thaw a k T w F)
include h
lemma windy {b H i m}(ht:H≤p.ext a T)(hv:m≤p.labels a b):
   |bank (w b) H i m| ≤ 6*(m:ℤ)*2^i:=by
   induction m with
   | zero=> simp [bank]
   | succ m ih=>
     have he:=ih (by omega)
     have hp := safe_d (h.child b m hv).1 (show H-i≤p.ext a T by omega)
     have hm : |dsign (w b m) (H-i)|≤(6:ℤ):= by
       rw [abs_le]; omega
     rw [bank_step]
     apply le_trans (abs_add_le _ _)
     push_cast
     rw [abs_mul,abs_of_nonneg (show 0 ≤ (2:ℤ)^i by positivity)]
     nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ (2:ℤ)^i by positivity)]

lemma timed {b H i}(ht:H≤p.ext a T):
    |p.evenH a w b H i| ≤ 6*p.labels a b*((2:ℤ)^i-1):=by
    induction i with
    | zero=>simp [evenH,sums]
    | succ i ih=>
      have hh:p.evenH a w b H (i+1) =
         p.evenH a w b H i+bank (w b) H i (p.labels a b):=sum_range_succ _ _
      rw [hh,pow_succ]
      apply le_trans (abs_add_le _ _)
      linarith [h.windy (b:=b) (i:=i) ht le_rfl]

lemma cutL {b H i n}(ht:H≤p.ext a T)(he:n≤p.labels a b):
    lb (enc (p.evenH a w b H i+bank (w b) H i n)) ≤ 3*(5+k*a.d+i)+2:= by
    let m:=p.labels a b
    let v:=p.evenH a w b H i+bank (w b) H i n
    apply Zbound _ _ (by omega)
    have hp: |v|≤12*m*(2:ℤ)^i:= by
       unfold v
       apply (abs_add_le ..).trans
       have hc: (n:ℤ) ≤ m:=by exact_mod_cast he
       have hh: |p.evenH a w b H i|≤6*m*((2:ℤ)^i-1):=h.timed ht
       nlinarith [h.windy (i:=i) ht he,mul_le_mul_of_nonneg_right hc (show 0 ≤ (2:ℤ)^i by positivity)]
    have hc: v.natAbs ≤ 12*m*2^i:=by
       have hg : ((v.natAbs:ℕ):ℤ)=|v|:=Int.natCast_natAbs v
       exact_mod_cast le_trans hg.le hp
    change v.natAbs < _
    rw [pow_add,pow_add]
    have hz:= h.count b
    change m < _ at hz
    apply hc.trans_lt
    apply Nat.mul_lt_mul_of_pos_right (show 12*m<2^5*2^(k*a.d) by omega) (by positivity)

lemma seed_size {b H i n}(ht:H≤p.ext a T)(hn:n≤p.labels a b):
    lb (enc (p.perch a w H i b n))+1 ≤ 200*(i+k*a.d):= by
   have he:k*a.d≥1:=by have hk:=h.pos; have hh:=h.ht.1; exact Nat.mul_pos (by omega) hh
   have h1:=lb_shift i; have h2:=lb_le_inc i
   have hg:=modest (lt_of_le_of_lt hn (h.count b)) he
   have hi(x y:ℤ) (he1:lb (enc x)≤3*(5+k*a.d+i)+2)(he2:lb (enc y)≤3*(5+k*a.d+i)+2):
          lb (enc ((i,2^i,n,x,y):Comb))+1 ≤ 200*(i+k*a.d):=by
     have hq0:=measure_pair x y
     have hq1:=measure_pair n (x,y)
     have hq2:=measure_pair ((2:ℕ)^i) (n,x,y)
     have hq3:=measure_pair i ((2:ℕ)^i,n,x,y)
     change Relay.measure _+1≤_
     change Relay.measure x≤_ at he1
     change Relay.measure y≤_ at he2
     change Relay.measure ((2:ℕ)^i)=_ at h1
     change Relay.measure i≤_ at h2
     change Relay.measure n≤_ at hg
     omega
   cases b
   · exact hi _ _ (h.cutL ht le_rfl) (h.cutL ht hn)
   exact hi _ _ (h.cutL ht hn) (h.cutL ht (Nat.zero_le _))

end Thaw
end Oven
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Finset
namespace Oven

namespace Thaw

variable {p:Oven} {a:Port} {k w F T}(h:p.Thaw a k T w F)
include h
omit h in
lemma age {t}(ht:t≤T):p.ext a t≤p.ext a T:= Nat.add_le_add_right ht _

lemma mounted {b T' t i n} (ht:t≤T)(he:T'=p.ext a t)(hi:i≤T'+1) (hn:n≤p.labels a b):
    span (bill k) a.d t (T'-i) (lb (enc (p.perch a w T' i b n))+1):= by
   have hc := h.seed_size (T:=T) (ht:=he ▸ (Oven.Thaw.age (p := p) (a := a) ht)) (i:=i) hn
   have hw:= h.pos; have hs := h.low; have hp:= h.ht.1
   let j:=T'-i
   have hj:j+i ≤ t+k*a.d+1:=by
      unfold j; unfold ext at he; omega
   unfold span bill
   change _ + 500*k*j ≤ _
   have hu:200 ≤500*k:=by omega
   have hl:(500*k)*(k+2) ≤500*k*(500*k):=by nlinarith
   have hz:(500*k)*(k*a.d+1)+200*k*a.d≤(500*k)*(500*k)*a.d:=by
        nlinarith [Nat.mul_le_mul_right a.d hl,Nat.mul_le_mul_left k hp]
   nlinarith [Nat.mul_le_mul_right i hu,Nat.mul_le_mul_left (500*k) hj]
lemma admits {b H t i n} (ht:t≤T)(he:H=p.ext a t)(hi:i≤H+1)(hn:n≤p.labels a b):
    a.l.state (price k) ⟨a.w,t⟩ (a.s (enc (p.perch a w H i b n))) := by
    refine ⟨h.ht.2.2,?_⟩
    have hc0:= h.pos
    have hp:1≤bill k:=by unfold bill; omega
    apply movespan _ h.ht.2.1
    have hs:=span_mono (h.mounted ht he hi hn) (D:=price k) (by unfold price; omega) hp
    unfold span price at *
    dsimp only at *
    omega

omit h in
lemma postcardQ (t): p.era a.l.x (postcard a.info t)=p.ext a t:=by simp [era, postcard,ext]
omit h in
lemma frameon (b:Bool) (H i n:ℕ) : (p.perch a w H i b n).1=i ∧ (p.perch a w H i b n).2.2.1=n:= by
    cases b <;> simp [perch,chT,chF,chart]

lemma frequent (b:Bool) {H t i n} (ht:t≤T)(he:H=p.ext a t)(hi:i≤H)(hn:n<p.labels a b):
    a.comp t (price k) (p.per b) (a.s (enc (p.perch a w H i b n)))
                                      (a.s (enc (p.perch a w H i b (n+1)))):= by
   let o:= p.perch a w H i b n
   let z:=p.rel a b n
   let f:=p.scans b
   have hv : z.comp (H-i) k f (z.s 0) (z.s (enc (dsign (w b n) (H-i)))) :=
               (h.child b n hn).2.digits _ ((Nat.sub_le ..).trans (he ▸ (Oven.Thaw.age (p := p) (a := a) ht)))
   let g (b:Bool) :Cub Slip ℕ := ⟨p.pointer b,p.pointerK b⟩
   have hh:p.pointer b a.l.x (postcard a.info t, enc o)=postcard z.info (H-i):= by
      have hr:o.2.2.1=n:=((frameon (p := p) (a := a) (w := w)) b H i n).2
      have hz:o.1=i:=((frameon (p := p) (a := a) (w := w)) b H i n).1
      dsimp only [pointer]; rw [dec_round,hr,hz,(postcardQ (p := p) (a := a)),← he]
      simp [rel,postcard,z]
   have ht1:=h.pos
   have hw:a.comp t (price k) (Cog.focus (g b) (p.scans b))
       (hold (enc o) (z.s 0)) (hold (enc o) (z.s (enc (dsign (w b n) (H-i))))) :=
         Cog.focus_word _ hv hh (h.mounted ht he (Nat.le_trans hi (by omega)) hn.le) h.ht.2.1
           (by unfold price bill; omega) (by omega) (by unfold bill; omega)
   refine .seq ?_ (.seq hw ?_)
   · exact etches _ _ (i:=o) rfl (h.admits ht he (hi.trans (by omega)) hn.le) hw.spots.1
   refine etches _ _ (i:=((enc o,enc (dsign (w b n) (H-i))):ℕ×ℕ))
                  ?_ hw.spots.2 (h.admits ht he (show i ≤ H+1 by omega) hn)
   simp [backq,o, p.ave]

omit h in
lemma testH (b:Bool)(H i n t):
   (gear _ (p.testK b)).f a.l.x (postcard a.info t,Pause (p.perch a w H i b n) a.src)=
                  decide (n<p.labels a b):=by
   rw [gear_at]; simp [test,postcard,((frameon (p := p) (a := a) (w := w)) b H i n).2,labels]

lemma throughoutH {H t i n} (b:Bool)(ht:t≤ T) (he:H=p.ext a t)(hi:i≤H)(hn:n≤p.labels a b):
     a.comp t (price k) (p.throughout b)
       (Pause (p.perch a w H i b n) a.src)
       (Pause (p.perch a w H i b (p.labels a b)) a.src) := by
   induction hn using Nat.decreasingInduction with
   | self=> exact .stop (by rw [(testH (p := p) (a := a) (w := w))]; simp) (h.admits ht he (hi.trans (by omega)) le_rfl)
   | of_succ n hf ih=> exact .more (by rw [(testH (p := p) (a := a) (w := w))]; simp [hf])
                                  (h.frequent b ht he hi hf) ih

lemma followQ {H i t}(ht:t≤T)(he:H=p.ext a t)(hi:i≤H):
   a.comp t (price k) p.coal (Pause (p.chT a w H i 0) a.src) (Pause (p.chT a w H (i+1) 0) a.src):=by
   have hz := h.throughoutH true ht he hi (Nat.zero_le _)
   have hu := h.throughoutH false ht he hi (Nat.zero_le _)
   have hp := h.admits ht he (Nat.succ_le_succ hi) (Nat.zero_le (p.labels a true))
   refine .seq hz (.seq ?_ (.seq hu ?_))
   · exact etches _ _ (p.enrol a w H i _) hz.spots.2 hu.spots.1
   exact etches _ _ (p.progress a w H i _) hu.spots.2 hp

omit h in
lemma icy (H i t):
   (gear _ p.stillK).f a.l.x (postcard a.info t,Pause (p.chT a w H i 0) a.src)=
                       decide (i ≤ p.ext a t):=by
    rw [gear_at]; simp [still,chart,chT,(postcardQ (p := p) (a := a)) t]

lemma gloveQ {H i t}(ht:t≤T)(he:H=p.ext a t)(hi:i≤H+1):
   a.comp t (price k) p.cold (Pause (p.chT a w H i 0) a.src)
                                  (Pause (p.chT a w H (H+1) 0) a.src):= by
   induction hi using Nat.decreasingInduction with
   | self=> exact .stop (by rw [(icy (p := p) (a := a) (w := w)),he]; simp) (h.admits (b:=true) (i:=H+1) (n:=0) ht he le_rfl (Nat.zero_le (p.labels a true)))
   | of_succ i hi ih=> exact .more (by rw [(icy (p := p) (a := a) (w := w)),← he]; simp; omega)
                          (h.followQ (i:=i) ht he (by omega)) ih

lemma finds {H t}(ht:t≤T)(he:H=p.ext a t):
   a.comp t (price k) p.astir (a.s 0) (Pause (p.chT a w H (H+1) 0) a.src):= by
   have hz := h.gloveQ ht he (Nat.zero_le _)
   refine .seq (etches (α:=ℕ) (i:=0) _ _ ?_ (a.stale h.ht t (price k) ?_) hz.spots.1) hz
   · simp [start,chT,chart,evenH,bank,sums]
   · have ht:=h.pos; unfold price bill; omega

end Thaw
end Oven
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter

lemma rangeQ (z:ℤ) : codeQ z≤ 31:=by unfold codeQ; omega
lemma resolve {n m:ℤ} (h: (n-2*m).natAbs ≤ 6) :
    diffd (codeQ n) (codeQ m)= n-2*m:=by
   unfold codeQ diffd; omega
lemma lifting {p c H q w R}(h:p.OK)(hv:100≤ c)(hh:Raised p c H q w)(he:Checked w R H):
     p.Feeds (liftarm q) (powder c) H w R:= by
   have hz(v :ℤ) : lb (codeQ v)+1≤ 8:= by
      have he:=lb_mono (rangeQ v); rw [show lb 31=5 by rfl] at he; omega
   refine ⟨he,⟨fun t ht=>?_⟩⟩
   have hc:c ≤ powder c:=by unfold powder; omega
   have hb : 1 ≤ c:= by omega
   let d:=dsign w t
   have hd: lb (enc d)+1 ≤ powder c * powder c:=by
      have he0:=lb_mono (slate_le _ (safe_d he ht))
      change lb (enc d)≤_ at he0
      have hh:lb capD≤20:=by decide
      change lb (bead 6 6)≤20 at hh
      nlinarith
   have hs(y:ℕ) := p.alone h t (powder c) (x:=y) (by omega)
   apply Lot.Mane.seq ((hh t ht).mono hc hb)
   by_cases hy:t=0
   · subst t
     apply Lot.Mane.yes
     · change (gear highZ highK).f _ (postcard p.info 0,Pause (codeQ (w 0)) p.src)=_
       rw [gear_at]; simp [highZ,postcard]
     · have hx:diffd (codeQ (w 0)) 0=dsign w 0:= by
           have he1:= safe_d he ht
           apply (resolve (n:=w 0) (m:=0) (by simpa [dsign] using he1)).trans
           simp [dsign]
       exact etches _ _ (i:=codeQ (w 0)) hx (((hh _ ht).mono hc hb).spots.2) (hs _ hd)
   · apply Lot.Mane.no
     · change (gear highZ highK).f _ (postcard p.info t,Pause (codeQ (w t)) p.src)=_
       rw [gear_at]; simp [highZ,postcard,hy]
     let G:Cub Slip ℕ:= ⟨_,earlyK⟩
     let a:=codeQ (w t)
     have ho:span 10 p.d t (t-1) (lb a+1):=by
        have hh:=h.1; have hz:=hz (w t)
        unfold span a; omega
     have hs0: p.comp t (powder c) (Cog.focus G q)
                 (hold a (p.s 0)) (hold a (p.s (codeQ (w (t-1))))) := by
       apply Cog.focus_word G (hh (t-1) (by omega)) ?_ ho h.2.1 (by unfold powder; omega) hb (by omega)
       simp [G,postcard,earlier]
     refine .seq ?_ (.seq hs0 ?_)
     · exact etches _ _ (i:=codeQ (w t)) rfl (((hh t ht).mono hc hb).spots.2) hs0.spots.1
     have hv := safe_d he ht
     rw [dsign,ite_eq_right hy] at hv
     exact etches _ _ (i:=((codeQ (w t),codeQ (w (t-1))):ℕ×ℕ)) ((resolve hv).trans (by simp [dsign,hy]))
                       hs0.spots.2 (hs _ hd)

end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter

namespace Coin

theorem place0 (a b)(h:1≤ b) : v (place a b)=(a:ℝ)/b:=by unfold v place; simp [show b-1+1=b by omega]
@[simp] lemma mul0 (a b):v (mult a b)=v a*v b:=by
    rw [mult,place0 _ _ (Nat.mul_pos (by omega) (by omega))]; simp only [v, Nat.cast_mul, Int.cast_mul]; rw [div_mul_div_comm]
@[simp] lemma add0 (a b):v (join a b)=v a+v b:=by
    rw [join, place0 _ _ (Nat.mul_pos (by omega) (by omega))]; simp only [v]; push_cast; field_simp
@[simp] lemma inv0 (a):v (inv a)=(v a)⁻¹:=by
   unfold inv; split
   · next he=> simp [he,v,ofZ]
   next he=>
     rw [place0 _ _ (by omega)]
     split
     · next h=>
       have ht: (a.1.natAbs:ℝ)=(a.1:ℝ):= by
          have he:a.1.natAbs=a.1.toNat:=by omega
          rw [he]; exact_mod_cast (show ((a.1.toNat:ℕ):ℤ)=a.1 by omega)
       rw [ht]; simp [v]
     · next h=>
       have ht: (a.1.natAbs:ℝ)=-(a.1:ℝ):= by
          have he:a.1.natAbs=(-a.1).toNat:=by omega
          rw [he]; exact_mod_cast (show (((-a.1).toNat:ℕ):ℤ)=-a.1 by omega)
       rw [ht]; simp only [v]; push_cast; field_simp
lemma low_eq (a b) : low a b=true ↔ v a ≤ v b:=by
   rw [v,v,div_le_div_iff₀ (by positivity) (by positivity),low,decide_eq_true_eq]
   norm_cast

@[simp] lemma min0 (a b):v (minimum a b)=min (v a) (v b):=by
    unfold minimum; split
    · next h=> simp [(low_eq _ _).1 h]
    · next h=> have ht:= low_eq a b; grind
@[simp] lemma max0 (a b):v (maximum a b)=max (v a) (v b):=by
    unfold maximum; split <;> have h:=low_eq a b <;> grind

lemma floorok (a:Coin): (floor0 a:ℝ)≤v a∧ v a ≤ (floor0 a:ℝ)+1:=by
   have h:(0:ℤ)<(a.2+1:ℕ):=by positivity
   have ht : 0<((a.2+1:ℕ):ℝ):=by positivity
   constructor
   · rw [v,le_div_iff₀ ht]
     exact_mod_cast (show floor0 a * ((a.2+1:ℕ):ℤ)≤ a.1 from (Int.le_ediv_iff_mul_le h).mp le_rfl)
   rw [v,div_le_iff₀ ht]
   have hp: a.1 < (floor0 a+1)*((a.2+1:ℕ):ℤ) := (Int.ediv_lt_iff_lt_mul h).mp (by dsimp only [floor0]; omega)
   exact_mod_cast hp.le

end Coin
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Finset

namespace Meld
variable (p:Meld)
open Oven

variable (a:Port)

lemma profile {T w k F} (h: p.P.Thaw a k T w F) {H} (hz:H≤p.P.ext a T)(b:Bool) :
     |(fp p a w H b).v-tally p a F b| ≤ 2*(p.P.labels a b)/(2:ℝ)^H := by
   let n:=p.P.labels a b
   have he : 0< (2:ℝ)^H:=by positivity
   have hp (j:ℕ) (hi:j<n) : |(w b j H:ℝ)/(2:ℝ)^H-F b j|≤2/(2:ℝ)^H := by
      have h1 := (h.child b j hi).1.2 H hz
      rw [div_sub' (ne_of_gt he),abs_div,abs_of_pos he,div_le_div_iff_of_pos_right he]
      simpa [mul_comm] using h1
   unfold fp tally; rw [Coin.place0 _ _ (Nat.one_le_pow _ _ (by omega))]
   push_cast; rw [sum_div,←sum_sub_distrib]
   calc
     _ ≤ _ := abs_sum_le_sum_abs ..
     _ ≤ ∑ _∈range n,2/(2:ℝ)^H:=sum_le_sum fun j hj=> hp j (mem_range.1 hj)
     _= _ := by simp [n] <;> ring

lemma plugv (w:DW)(t):
   (p.plug a w t).v=2^t*(p.f.f a.l.x (a.info,p.fp a w (p.P.ext a t) true,p.fp a w (p.P.ext a t) false)).v:=by
   let H:=p.P.ext a t
   unfold plug result
   rw [p.P.finished]; dsimp only
   rw [show ((dec (postcard a.info t)):History)=(a.info,t) from Wire.eq _]
   have hm: min (2^(H+1)) (2^t)=2^t:=min_eq_right
                      (Nat.pow_le_pow_right (Nat.zero_lt_two) (by unfold H Oven.ext; omega))
   have hz(h): (2^(h+1))/2=(2:ℕ)^h:=by rw [pow_succ]; omega
   change (Coin.mult (Coin.ofZ ((min (_^(H+1)) (2^t):ℕ):ℤ)) _).v=_
   rw [hm]; unfold fp; simp only [Coin.mul0,Coin.ofv,hz]; norm_cast

theorem recipe {k T w F L V}(h:p.P.Thaw a k T w F)(hl:p.Lip a L V F):
    Checked (p.out a w) V T := by
   refine ⟨hl.on,fun t ht=>?_⟩
   let H:=p.P.ext a t
   let E:= (2:ℝ)^t
   let D:= (2:ℝ)^H
   let x:=p.fp a w H true
   let y:=p.fp a w H false
   have h1 := p.profile a h (Oven.Thaw.age (p := p.P) (a := a) ht) true
   have h2 := p.profile a h (Oven.Thaw.age (p := p.P) (a := a) ht) false
   have hu:=hl.ht; have hg:=hl.rate; push_cast at hg
   let M:=(2:ℝ)^p.P.margin.f a.l.x a.info
   let n:ℝ:=p.P.labels a true; let m:ℝ:=p.P.labels a false
   let e:=|x.v-p.tally a F true|; let d:=|y.v-p.tally a F false|
   change e≤ 2*n/D at h1
   change d≤ 2*m/D at h2
   have hv:0<D:=by dsimp [D] <;> positivity
   have he1:1≤ E:=one_le_pow₀ (by norm_num)
   have hm:1≤ M:=one_le_pow₀ (by norm_num)
   have hn:0≤n:=by dsimp [n] <;> positivity
   have hn2:0 ≤ m:=by dsimp [m] <;> positivity
   have hp:D=E*M:=by unfold D H Oven.ext; rw [pow_add]
   change L*4*(n+m+1) ≤ M at hg
   have hh : 2*(n+m)≤D:= by nlinarith [mul_le_mul_of_nonneg_right hu (show 0≤n+m by linarith)]
   rw [le_div_iff₀ hv] at h1 h2
   have hh1:e≤1:=by nlinarith
   have hh2:d≤1:=by nlinarith
   have heq:=hl.met _ _ hh1 hh2
   let Z:=(p.f.f a.l.x (a.info,x,y)).v
   change |Z-V|≤L*(e+d) at heq
   have hr:E*(L*(e+d)) ≤ 1:=by
      have h0: E* (L*(e+d))*D ≤ E*(L*(2*n+2*m)) :=by
          have hx := mul_le_mul_of_nonneg_left
                  (show (e+d)*D≤ 2*n+2*m by linarith)
                  (show 0≤ E*L by apply mul_nonneg <;> linarith)
          nlinarith
      have hx : E*(L*(2*n+2*m)) ≤ D:= le_trans (mul_le_mul_of_nonneg_left
                  (show L*(2*n+2*m)≤ M by nlinarith) (show 0≤E by linarith)) hp.symm.le
      nlinarith
   have heq1:|E*Z-E*V|≤1:=by
        rw [←mul_sub,abs_mul,abs_of_nonneg (show 0≤E by linarith)]
        exact (mul_le_mul_of_nonneg_left heq (show 0≤E by linarith)).trans hr
   have hz:=Coin.floorok (p.plug a w t)
   rw [p.plugv] at hz
   let Y:ℝ:=p.out a w t
   change Y ≤ E*Z ∧ E*Z≤Y+1 at hz
   change |Y-E*V| ≤2
   rw [abs_le] at heq1 ⊢; constructor <;> linarith

theorem stream {k T w F L V}(h:p.P.Thaw a k T w F)(hl:p.Lip a L V F):
    a.Feeds p.cooked (powder (price k)) T (p.out a w) V := by
   have hs:=h.pos
   have hp:100≤price k:=by unfold price bill; omega
   apply lifting h.ht hp _ (p.recipe a h hl)
   intro t ht
   have hz:= h.finds ht rfl
   have hB: lb (codeQ (p.out a w t))+1≤ price k*price k:=by
     have hq:=lb_mono (rangeQ (p.out a w t))
     rw [show lb 31=5 by rfl] at hq; nlinarith
   exact .seq hz (etches _ _ rfl hz.spots.2 (a.alone h.ht t (price k) (by omega) hB))

end Meld
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Analysis Finset

lemma rankN_v (S:Finset ℕ)(p:ℕ→ℕ)(k:ℕ):
   (rankN S p k:ℝ)=rank S (fun i=>(p i:ℝ)) k:=by unfold rankN; exact Classical.choose_spec (existsN S p k)

lemma aboveN {S p k i}:
    i < rankN S p k ↔ k < countgt S p i:= by
   classical
   have h1:= @rank_gt ℕ S (fun j=>(p j:ℝ)) k (i:ℝ) (Nat.cast_nonneg _)
   rw [←rankN_v] at h1
   simpa [countgt] using h1
lemma topN {S p k i}(h:0 < i):
    i ≤ rankN S p k ↔ k < countge S p i:= by
   classical
   have h1:= @rank_ge ℕ S (fun j=>(p j:ℝ)) k (i:ℝ) (by exact_mod_cast h)
   rw [← rankN_v] at h1
   simpa [countge] using h1

lemma earns {S p k i}(h:emin S p k i):
    p i=rankN S p k∧0 < rankN S p k:=by
    have he: rankN S p k ≤ p i:=le_of_not_gt (mt aboveN.1 (not_lt_of_ge h.2.1))
    have hg: p i ≤ rankN S p k:=(topN h.1).2 h.2.2
    exact ⟨le_antisymm hg he,lt_of_lt_of_le h.1 hg⟩
lemma excels {S p k}(h:0 < rankN S p k):∃ i∈S,emin S p k i:= by
   classical
   let f:=fun j=>(p j:ℝ)
   have hh:=rank_member S f k
   unfold f at hh; rw [← rankN_v] at hh
   rcases mem_insert.1 hh with h1|h1
   · have hz: (0:ℝ)<↑(rankN S p k):=by exact_mod_cast h
     linarith
   obtain ⟨i,hi,e⟩:= mem_image.1 (mem_filter.1 h1).1
   have hk:p i=rankN S p k:= by exact_mod_cast e
   refine ⟨i,hi, hk.symm ▸ h, Nat.le_of_not_lt (by
      rw [← aboveN,hk]
      simp), (topN (hk.symm ▸ h)).1 hk.le⟩

lemma scaled_rank {S:Finset ℕ} {p:ℕ→ℝ}{k:ℕ}{L:ℝ}(h:0<L):
    rank S (fun i=>L*p i) k=L*rank S p k:= by
   classical
   let a:=rank S (fun i=>L*p i) k
   let b:=rank S p k
   have h1:=rank_nn S p k
   have h2:=rank_nn S (fun i=>L*p i) k
   change a=L*b
   by_contra! hx
   rcases lt_or_gt_of_ne hx with ht|ht
   · have hz:a/L<b:=(div_lt_iff₀ h).2 (by linarith)
     have hm:= (rank_gt (div_nonneg h2 h.le)).1 hz
     simp only [div_lt_iff₀ h] at hm
     suffices a<a by linarith
     rw [show a<a↔ k<(S.filter (fun i=>a<L*p i)).card from rank_gt h2]
     simpa only [a,mul_comm L] using hm
   · have dm:L*b<a:=ht
     have hm:= (rank_gt (mul_nonneg h.le h1)).1 dm
     suffices b<b by linarith
     apply (rank_gt h1).mpr
     simpa [h] using hm

lemma clipped_rank (S:Finset ℕ)(p:ℕ→ℝ)(k:ℕ) :
    rank S (fun i=>max 0 (p i)) k=rank S p k:= by
   classical
   let a:=rank S (fun i=>max 0 (p i)) k; let b:=rank S p k
   have h1:0≤a:=rank_nn ..; have h2:0≤b:=rank_nn ..
   by_contra hn
   change a≠b at hn
   rcases lt_or_gt_of_ne hn with he|he
   · have hm:= (rank_gt h1).mp he
     apply (lt_irrefl a)
     apply (rank_gt h1).mpr
     simpa only [lt_max_iff,not_lt.mpr h1,false_or] using hm
   · have e:= show b<a from he
     have hm:= (rank_gt h2).mp e
     apply (lt_irrefl b)
     apply (rank_gt h2).mpr
     simpa only [lt_max_iff,not_lt.mpr h2,false_or] using hm

lemma sweepV {S:Finset ℕ}{f:ℕ→ Tape}{V:ℕ→ℝ}{k H}
    (h:∀ i∈S,Checked (f i) (V i) H):
    Checked (fun t=> (rankN S (fun i=> (f i t).toNat) k:ℤ)) (rank S V k) H:=by
   have hp:=rank_nn S V k
   refine ⟨by rw [abs_of_nonneg hp]; exact rank_le (by norm_num) (fun i hi=> (abs_le.1 (h i hi).1).2),
              fun t ht=>?_⟩
   let a(i):ℝ:=f i t
   have hz:= rank_lip (s:=S) (f:=a) (g:=fun i=>2^t * V i) (K:=k) (show (0:ℝ)≤2 by norm_num)
                (fun i hi=>(h i hi).2 t ht)
   have he : (fun i=>max 0 (a i))=(fun i=> ((f i t).toNat:ℝ)):=by
       ext i; by_cases hk:0≤ f i t
       · rw [max_eq_right (by dsimp [a]; exact_mod_cast hk)]
         dsimp [a]; have hz : ((f i t).toNat:ℤ)=f i t:=by omega
         exact_mod_cast hz.symm
       rw [show (f i t).toNat=0 by omega]
       have hh0 := (show a i ≤ 0 by dsimp [a]; exact_mod_cast (by omega: f i t≤0))
       simp [hh0]
   rw [← clipped_rank S a, he,scaled_rank (by positivity)] at hz
   push_cast
   rw [rankN_v]
   exact hz
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Finset Analysis
namespace Survey
variable (p:Survey)(a:Port)

namespace Clue
variable {p a c T F w}(h:p.Clue a c T F w)
include h
lemma coal (i j) (hi:i<p.topC a)(hj:j<p.topC a):
    p.light.Thaw (p.nest a i j) c T
                   (fun b _=> if b then w i else w j) (fun b _=> if b then F i else F j):=by
   refine ⟨h.cp,h.ok,Nat.zero_le _,fun b=>?_,fun b l _=>?_⟩
   · have hh:1 ≤ c*a.d:= by have ht:=h.cp; have :=h.ok.1; nlinarith
     change 1< 2^(c*a.d); exact lt_of_lt_of_le (by omega:1< c*a.d+1) (growing _)
   · cases b
     · have hp:p.light.rel (p.nest a i j) false l=p.oper a j:=by
          simp [Oven.rel,light,startP,nest,oper]
       rw [hp]; exact h.bench j hj
     · have hp:p.light.rel (p.nest a i j) true l=p.oper a i:=by simp [Oven.rel,light,startP,nest,oper]
       rw [hp]; exact h.bench i hi
omit h in
lemma tight_exam (A B:ℕ):lb (enc (scrutiny A B))+1≤300:=by
    obtain ⟨a0,a1,a2⟩:=show (scrutiny A B).1≤1 ∧ (scrutiny A B).2.1≤1 ∧ (scrutiny A B).2.2≤32 from by
       unfold scrutiny; have hs := rangeQ (A:ℤ); grind
    generalize he:scrutiny A B=f at *
    rcases f with ⟨x,y,z⟩
    have he:= measure_pair x (y,z); have hf:=measure_pair y z
    change x≤1 at a0; change y≤1 at a1; change z≤32 at a2
    have ht: Relay.measure x≤lb 1:=lb_mono a0
    have hu: Relay.measure y≤lb 1:=lb_mono a1
    have hp:Relay.measure z≤lb 32:=lb_mono a2
    change Relay.measure (x,y,z)+1≤300
    rw [lb_one] at ht hu; rw [show lb 32=6 by rfl] at hp; omega
lemma bite {i j t}(ht:t≤T)(hi:i<p.topC a)(hj:j<p.topC a):
    (p.nest a i j).comp t (Oven.price c) p.fetchOne
            (a.s 0) (Pause (scrutiny (w i t).toNat (w j t).toNat) a.src):=by
   let v: DW:= fun b _ => if b then w i else w j
   have h1:= (h.coal i j hi hj).finds ht rfl
   let z:=p.nest a i j
   apply Lot.Mane.seq h1
   have hp:300≤Oven.price c:=by have he:=h.cp; unfold Oven.price Oven.bill; omega
   refine etches _ _ ?_ h1.spots.2 (z.alone h.ok _ _ ?_ ?_)
   · rw [Oven.finished]
     simp [asses,Oven.labels,light,Oven.ext]
   · omega
   have hc:= tight_exam (w i t).toNat (w j t).toNat
   nlinarith

lemma license0 {i j t s:ℕ} {e:Exam} (hi:i≤p.topC a)(hj:j≤p.topC a)
    (g1:e.1≤p.topC a)(g2:e.2.1≤p.topC a)(g3:e.2.2≤32)(g4:s≤32):
    span (Oven.price c) a.d t t (lb (enc ((i,j,e,s):Hoard))+1):=by
    rcases e with ⟨x,y,z⟩
    change x≤_ at g1; change y≤_ at g2; change z≤_ at g3
    have hl:=h.ok.1; have hp:=h.cp
    have HA:=h.amp
    have hh {t} (h:t≤p.topC a): Relay.measure t≤ c*a.d :=
        modest (h.trans_lt HA) (by nlinarith)
    have ht {p:ℕ}(h:p≤32): Relay.measure p≤6:=lb_mono (y:=32) h
    have hz:=measure_pair x (y,z); have hx:=measure_pair y z
    have hv:=measure_pair (x,y,z) s
    have hm:=measure_pair j ((x,y,z),s)
    have hu:=measure_pair i (j,(x,y,z),s)
    have h1:=hh hi; have h2:=hh hj; have h3:=hh g1; have h4:=hh g2
    have h5:=ht g3; have h6:=ht g4
    unfold span Oven.price Oven.bill
    have he1: Relay.measure ((i,j,(x,y,z),s):Hoard)+1 ≤ 100*(c*a.d+1):=by omega
    change Relay.measure ((i,j,(x,y,z),s):Hoard)+1+_≤_
    nlinarith [Nat.mul_le_mul_right a.d (show 200*c≤2000*c*(2000*c) by nlinarith)]

lemma good0 {i j t s : ℕ} {e:Exam} (hi:i≤p.topC a)(hj:j≤p.topC a)
    (g1:e.1≤p.topC a)(g2:e.2.1≤p.topC a)(g3:e.2.2≤32)(g4:s≤32):
    a.l.state (priceB c) ⟨a.w,t⟩ (Pause ((i,j,e,s):Hoard) a.src):= by
   have hz:= h.license0 (t:=t) hi hj g1 g2 g3 g4
   have hp := h.cp
   have ht:=span_mono hz (D:=priceB c) (by unfold priceB; omega)
                           (by unfold Oven.price Oven.bill; omega)
   refine ⟨h.ok.2.2,movespan ?_ h.ok.2.1⟩
   unfold span Pause at *; dsimp only; omega

end Clue
end Survey
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill.Survey
open Relay Counter Finset Analysis

lemma volley (N:ℕ→ℕ)(i j s:ℕ):
   chargeQ (i,j,sec N i j,s) (scrutiny (N i) (N j))=(i,j+1,sec N i (j+1),s):=by
   dsimp only [chargeQ,scrutiny,sec,countgt,countge,residue]
   simp only [swing, Nat.add_one_ne_zero,ite_false, if_false]
lemma sec0 (N:ℕ→ℕ)(i:ℕ):sec N i 0=(0,0,0):=by simp [sec,countgt,countge]
lemma secb (N:ℕ→ℕ)(i j:ℕ):
   (sec N i j).1≤j ∧ (sec N i j).2.1≤j ∧ (sec N i j).2.2≤32:=by
   dsimp only [sec,countgt,countge,residue]
   refine ⟨?_,?_,?_⟩
   · simpa using card_filter_le (range j) (fun x=> N i < N x)
   · simpa using card_filter_le (range j) (fun x=> N i≤N x)
   have he:=rangeQ (N i); grind

namespace Clue
variable {p:Survey} {a:Port} {c:ℕ} { T F w}(h:p.Clue a c T F w)
include h

lemma rootP {i j t s}(hi:i≤p.topC a)(hj:j≤p.topC a)(hs:s≤32):
    a.l.state (priceB c) ⟨a.w,t⟩ (Pause ((i,j,sec (N w t) i j,s):Hoard) a.src):=
    let g:=secb (N w t) i j
    h.good0 hi hj (g.1.trans hj) (g.2.1.trans hj) g.2.2 hs

lemma pollen {i j t s}(ht:t≤T)(hi:i<p.topC a)(hj:j<p.topC a)(hs:s≤32) :
    a.comp t (priceB c) p.per (Pause ((i,j,sec (N w t) i j,s):Hoard) a.src)
          (Pause ((i,j+1,sec (N w t) i (j+1),s):Hoard) a.src):=by
   let G:Cub Slip ℕ := ⟨_,passK⟩
   let o:Hoard:=(i,j,sec (N w t) i j,s)
   let v:= scrutiny (N w t i) (N w t j)
   have ht0:=h.bite ht hi hj
   have hh:=secb (N w t) i j
   have hg:=h.cp
   have he:a.comp t (priceB c) (Cog.focus G p.fetchOne) (hold (enc o) (a.s 0))
                                      (hold (enc o) (Pause v a.src)) := by
      apply Cog.focus_word G ht0 ?_ (h.license0 hi.le hj.le (hh.1.trans hj.le) (hh.2.1.trans hj.le) hh.2.2 hs)
                     h.ok.2.1 (by unfold priceB; omega) (by unfold Oven.price Oven.bill; omega)
                                                 (by unfold Oven.price Oven.bill; omega)
      simp [G,passQ,postcard,nest]
   refine .seq (etches _ _ (i:=o) rfl (h.rootP hi.le hj.le hs) he.spots.1) (.seq he ?_)
   exact etches _ _ (i:=((enc o,enc v):ℕ×ℕ)) (by simp [regain,o,v,volley]) he.spots.2 (h.rootP hi.le hj hs)

omit h in
lemma checkplane (t i j e s b):
   (gear _ (p.moreK b)).f a.l.x (postcard a.info t,Pause ((i,j,e,s):Hoard) a.src)=
                    decide ((if b then i else j)<p.topC a):= by
   rw [gear_at]; simp [moreB,topC,postcard]
lemma field0 {i j t s}(ht:t≤T)(hi:i<p.topC a)(hj:j≤p.topC a)(hs:s≤32):
    a.comp t (priceB c) p.pane (Pause ((i,j,sec (N w t) i j,s):Hoard) a.src)
                     (Pause ((i,p.topC a,sec (N w t) i (p.topC a),s):Hoard) a.src):=by
   induction hj using Nat.decreasingInduction with
   | self=> exact .stop (by rw [(checkplane (p := p) (a := a))]; simp) (h.rootP hi.le le_rfl hs)
   | of_succ j hj ih=> exact .more (by rw [(checkplane (p := p) (a := a))]; simp [hj]) (h.pollen ht hi hj hs) ih
omit h in
lemma carr (t i):car p a w t i≤32:= by
    unfold car; split <;> first | omega|exact le_trans (rangeQ _) (by omega)
omit h in
lemma intensity {i t}(hi:i<p.topC a):
    p.totalize a.l.x (postcard a.info t,i,p.topC a,sec (N w t) i (p.topC a), car p a w t i)=
           (i+1,0,sec (N w t) (i+1) 0,car p a w t (i+1)):=by
   classical
   let Q(j):Prop:= emin (range (p.topC a)) (N w t) (p.targetK a) j
   have hn:p.topC a≠0:=by omega
   rw [sec0]; unfold totalize; simp only [postcard,dec_round,sec,ite_eq_right hn]
   by_cases ht:Q i
   · obtain ⟨h1,h2,h3⟩:=ht
     have he: car p a w t (i+1)=codeQ (N w t i):=by
         unfold car; rw [ite_eq_left ⟨i,by omega,show Q i from ⟨h1,h2,h3⟩⟩, (earns (show Q i from ⟨h1,h2,h3⟩)).1]
     simp only [residue,show N w t i≠0 by omega,ite_false, if_false,he]; simp_all [targetK]
   · have he: car p a w t (i+1)=car p a w t i:=by
       have hl : (∃ j < i+1,Q j) ↔ ∃ j < i,Q j:=by
          constructor
          · rintro ⟨j,e,h⟩; refine ⟨j,?_ ,h⟩
            have hg : j ≠ i:=fun h0=>by subst j; contradiction
            omega
          rintro ⟨j,e,h⟩; exact ⟨j,by omega,h⟩
       unfold car; simp_rw [show (∃ j < i+1,emin ..) ↔ _ from hl]
       simp [Q]
     unfold Q emin targetK at ht
     rw [he]; unfold residue; grind

lemma stream0 {t i}(ht:t≤T)(hi:i≤p.topC a):
    a.comp t (priceB c) p.bulb (Pause ((i,0,sec (N w t) i 0,car p a w t i):Hoard) a.src)
         (Pause ((p.topC a,0,sec (N w t) (p.topC a) 0,car p a w t (p.topC a)):Hoard) a.src):= by
   induction hi using Nat.decreasingInduction with
   | self=> exact .stop (by rw [(checkplane (p := p) (a := a))]; simp) (h.rootP le_rfl (Nat.zero_le _) ((carr (p := p) (a := a) (w := w)) t _))
   | of_succ i hi ih=>
     have hp:=h.field0 ht hi (Nat.zero_le _) ((carr (p := p) (a := a) (w := w)) t i)
     refine .more (by rw [(checkplane (p := p) (a := a))]; simp [hi]) (.seq hp (etches _ _ ((intensity (p := p) (a := a) (w := w)) hi) hp.spots.2 ih.spots.1))
                   ih

lemma tasked :
    a.Feeds p.poll (powder (priceB c)) T
       (fun t=> (rankN (range (p.topC a)) (N w t) (p.targetK a):ℤ)) (rank (range (p.topC a)) F (p.targetK a)):= by
    have hp: 100≤priceB c:=by have hg:=h.cp; unfold priceB Oven.price Oven.bill; omega
    apply lifting h.ok hp
    · intro t ht
      have he := h.stream0 ht (Nat.zero_le _)
      have hx: car p a w t (p.topC a)=codeQ (rankN (range (p.topC a)) (N w t) (p.targetK a)):= by
         unfold car
         split <;> first | rfl|
           next hh=>
              generalize hA:rankN (range (p.topC a)) (N w t) (p.targetK a)=r
              by_cases hz : 0 < r
              · rw [← hA] at hz; obtain ⟨i,hi,hk⟩:=excels hz; exact (hh ⟨_,mem_range.1 hi,hk⟩).elim
              rw [show r=0 by omega]; rfl
      refine .seq (etches _ _ (i:=0) ?_ (a.stale h.ok t (priceB c) (by omega)) he.spots.1)
              (.seq he (etches _ _ hx he.spots.2 ?_))
      · simp [car,sec0,zeroQ]
      apply a.alone h.ok t (priceB c) (by omega)
      have ht : lb (codeQ (rankN (range (p.topC a)) (N w t) (p.targetK a)))≤lb 31:=lb_mono (rangeQ _)
      rw [show lb 31=5 by rfl] at ht
      change lb (codeQ (rankN (range (p.topC a)) (N w t) (p.targetK a)))+1 ≤ _
      nlinarith
    exact sweepV (fun i hi=>(h.bench i (mem_range.1 hi)).1)
end Clue
end ExactDerandomization.Rill.Survey

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_QueryPrograms
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.Reed.Board.centeral _root_.OAI.ExactDerandomization.Reed.Board.numbers _root_.OAI.ExactDerandomization.Sub.decname
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Bounded query programs with explicit scratch space and finite-margin guarantees.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! cost calculus for prefix recipes. -/
namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset
lemma unit1 (d):1 ≤ unitB d:=one_le_pow₀ (by norm_num)
lemma mass1(r d):1 ≤ massB r d:= unit1 _
lemma mass0(r d):0< massB r d:= by unfold massB; positivity
lemma swellB {c d:ℕ}(h:1 ≤ d) : (c:ℝ)< massB c d:= by
    have h1: c<2^c:=by have he:=growing c; omega
    have hh:= lt_of_lt_of_le h1
            (Nat.pow_le_pow_right Nat.zero_lt_two (show c  ≤  c*d by nlinarith))
    unfold massB; exact_mod_cast hh
lemma mass_mul (r k d):massB (r+k) d=massB r d*massB k d:=by unfold massB; rw [add_mul,pow_add]
lemma amplitude {p:Port} {c T i f v}(h:Ears p c T i f v): |v| ≤  massB i p.d:= by
    obtain ⟨w,h,-⟩:=h
    obtain ⟨hb,-⟩:=h
    rw [abs_div,abs_of_pos (mass0 ..),div_le_one (mass0 ..)] at hb
    exact hb
lemma fewer {p:Port}{f c H w F}(h:p.Feeds f c H w F){D T}(he:1 ≤ c)(hk:c  ≤ D)(hv:T ≤  H):
    p.Feeds f D T w F :=
   ⟨⟨h.1.1,fun t hi=>h.1.2 t (hi.trans hv)⟩,
       ⟨fun t hi=>(h.2.digits t (hi.trans hv)).mono hk he⟩⟩
lemma counted {p:Port}{k}(h:Align p k)(i):
    (amount k i p.l.x p.info:ℝ)=massB i p.d:=by
    rw [amount,h.2.2,massB,Nat.mul_comm,pow_mul]; push_cast; rfl
lemma scalen {p:Port}{k}(h:Align p k)(i):(scaleC k i p.l.x p.info).v=massB i p.d:=by
    rw [scaleC,Coin.ofv]; push_cast; exact counted h i

namespace Bid

variable (p:Bid)

lemma behold {x y:ℝ}{d :ℕ}(s:0< d) (e i j o:ℕ) (u:p.Fit e i j)
    (he:|x| ≤ massB i d)(ht:|y| ≤ massB j d)
    {a b:ℝ}(hi:|a-x/massB i d| ≤ 1)(hk:|b-y/massB j d| ≤ 1):
       |p.truef (a*massB i d) (b*massB j d)/massB o d - p.truef x y/massB o d|  ≤
          massB (e+i+j) d*(|a-x/massB i d|+|b-y/massB j d|):=by
    let I:=massB i d; let J:=massB j d
    have hh1:=mass0 i d; have hh2:=mass0 j d
    let v:= |a-x/I|; let w:=|b-y/J|
    have h1: |a*I-x|=I*v:=by
       unfold I v; rw [show a*I-x=I*(a-x/I) from by unfold I; field_simp]
       rw [abs_mul,abs_of_pos hh1]
    have h2: |b*J-y|=J*w:= by
       have he':b*J-y=J*(b-y/J):=by unfold J; field_simp
       rw [he',abs_mul]; exact congrArg (fun t=> t*w) (abs_of_pos hh2)
    have ha: |a*I|  ≤ 2*I := by
       change v ≤ 1 at hi; change 0<I at hh1; change |x| ≤ I at he
       have hh:= abs_add_le (a*I-x) x
       rw [sub_add_cancel] at hh; nlinarith
    have hb:|b*J| ≤ 2*J:=by
       change w ≤ 1 at hk; change 0<J at hh2; change |y| ≤ J at ht
       have hh:= abs_add_le (b*J-y) y; rw [sub_add_cancel] at hh; nlinarith
    have hz:=u.sturdy s ha hb (le_trans he (by linarith)) (le_trans ht (by linarith))
    rw [←sub_div,abs_div,abs_of_pos (mass0 o d)]
    apply le_trans (div_le_self (abs_nonneg _) (mass1 o d))
    apply le_trans hz
    rw [h1,h2, mass_mul,mass_mul]
    have ht : 1 ≤ I:= mass1 ..; have hp:1 ≤ J:=mass1 ..
    change massB e d*(I*v+J*w)  ≤  massB e d*I*J*(v+w)
    rw [show massB e d*I*J*(v+w)=massB e d*(I*J*(v+w)) by ring]
    apply mul_le_mul_of_nonneg_left _ (mass0 e d).le
    have hv:0 ≤ I*v:=mul_nonneg (by unfold I; positivity) (abs_nonneg _)
    have hx0:0 ≤ J*w:=mul_nonneg (by unfold J; positivity) (abs_nonneg _)
    nlinarith

end Bid

end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill

namespace Doop

lemma down_clip (x y:ℝ) : |(max x 1)⁻¹-(max y 1)⁻¹| ≤ |x-y| := by
   let a:= max x 1; let b:=max y 1
   have ha:1  ≤  a:=le_max_right ..
   have hb:1 ≤  b:=le_max_right ..
   have he:a⁻¹-b⁻¹=(b-a)/(a*b):=by field_simp
   have hv : |b-a| ≤ |x-y|:=by
      unfold b a; grind
   change |a⁻¹-b⁻¹| ≤ _
   rw [he,abs_div,abs_of_nonneg (show 0≤a*b by nlinarith)]
   exact le_trans (div_le_self (abs_nonneg _) (by nlinarith)) hv
lemma legit (p:Doop)(i j):p.ration.Fit (fast i j) i j:=by
   refine ⟨fun a b=>?_,fun {d} he {x y z t} hx hy hz ht=>?_⟩
   · cases p <;> simp [ration,gate,val,sub_eq_add_neg]
   let I:=massB i d; let J:=massB j d; let K:=massB (fast i j) d
   have h1:1 ≤ I:=mass1 ..; have h2:1 ≤ J:=mass1 ..
   have hu:2 ≤ massB 2 d:=le_of_lt (by simpa using swellB (c:=2) he)
   have hi : 2*I  ≤  K :=by unfold K fast; rw [mass_mul,mass_mul]; change 2*I ≤ I*J*_; nlinarith [mul_le_mul_of_nonneg_left hu (show 0≤I*J by nlinarith)]
   have hj : 2*J  ≤  K :=by unfold K fast; rw [mass_mul,mass_mul]; change 2*J ≤ I*J*_; nlinarith [mul_le_mul_of_nonneg_left hu (show 0≤I*J by nlinarith)]
   let a:=|x-z|; let b:=|y-t|
   have ha:0 ≤ a:=abs_nonneg _; have hb:0 ≤ b:=abs_nonneg _
   have hg:a+b ≤ K*(a+b):=by nlinarith
   cases p
   · change |x+y-(z+t)| ≤ K*(a+b); rw [show _-_=x-z+(y-t) by ring]; exact (abs_add_le ..).trans hg
   · change |x-y-(z-t)| ≤ K*(a+b); rw [show _-_=x-z-(y-t) by ring]; exact (abs_sub _ _).trans hg
   · change |x*y-z*t| ≤ K*(a+b)
     have he1:|x-z| *|y| ≤ a*K:=mul_le_mul_of_nonneg_left (hy.trans hj) ha
     have he2:|y-t| *|z| ≤ b*K:=mul_le_mul_of_nonneg_left (hz.trans hi) hb
     rw [show x*y-z*t=(x-z)*y+(y-t)*z by ring]
     apply le_trans (abs_add_le ..)
     rw [abs_mul,abs_mul]; nlinarith
   · apply le_trans _ hg; simp only [val,ration]; dsimp only [a,b]; grind
   · apply le_trans _ hg; simp only [val,ration]; dsimp only [a,b]; grind
   · exact (down_clip x z).trans ((le_add_of_nonneg_right hb).trans hg)

lemma geom (p:Doop) (i j d:ℕ) (h:0<d) {x y:ℝ}
   (hx: |x| ≤ massB i d)(hy:|y| ≤ massB j d):
   |p.val x y| ≤ massB (fast i j) d:=by
   let I:=massB i d; let J:=massB j d
   let K:=massB 2 d
   have hs:2 ≤ K:=le_of_lt (by simpa [K] using swellB (c:=2) h)
   have hi:1 ≤ I:=mass1 ..; have hj:1 ≤ J:=mass1 ..
   unfold fast; rw [mass_mul, mass_mul]
   change |p.val x y| ≤ I*J*K
   change |x| ≤ I at hx; change |y| ≤ J at hy
   have hu := mul_le_mul_of_nonneg_left hs (show 0≤I*J by nlinarith)
   have hh: |x|+|y| ≤ I*J*K:=by nlinarith
   cases p
   · exact (abs_add_le ..).trans hh
   · exact (abs_sub ..).trans hh
   · change |x*y| ≤ _; rw [abs_mul]
     nlinarith [mul_le_mul hx hy (abs_nonneg _) (show 0 ≤ I by linarith)]
   · refine le_trans ?_ hh; simp [val,min_def]; split <;> have :=abs_nonneg y <;> have := abs_nonneg x <;> linarith
   · refine le_trans ?_ hh; simp [val,max_def]; split <;> have :=abs_nonneg y <;> have := abs_nonneg x <;> linarith
   · change |(max x 1)⁻¹| ≤ _
     have hc:1  ≤  max x 1:=le_max_right ..
     rw [abs_inv,abs_of_nonneg (by linarith)]
     exact le_trans (inv_le_one_of_one_le₀ hc) (by nlinarith)

end Doop

namespace Brick

lemma each0 (p:Knob)(f:Cub CoinQuery Coin)(i:ℕ)(s:Port)(H)(ha:Align s p)
   (hl:Live s p H){v}(hv:(f.f s.l.x (s.info,s.src)).v=v)
   (he:|v| ≤ massB i s.d):
   s.Feeds (solo p f i) (powder 100) H (tapeR p f i s) (v/massB i s.d):=by
   apply lifting ha.1 (by omega)
   · intro t ht
     refine .edit rfl (s.stale ha.1 t _ (by omega)) (s.alone ha.1 t 100 ?_ ?_)
     · omega
     have h1:=lb_mono (rangeQ (tapeR p f i s t))
     rw [show lb 31=5 by rfl] at h1; omega
   refine ⟨by rw [abs_div,abs_of_pos (mass0 ..)]; exact (div_le_one (mass0 ..)).2 he,
              fun t ht=>?_⟩
   let u:=tapeR p f i s t
   have hg:=Coin.floorok (center p f i s.l.x (postcard s.info t,0,s.src))
   have hz : 2^t  ≤  p.store.f s.l.x s.info:= le_trans (Nat.pow_le_pow_right Nat.zero_lt_two ht) hl
   let g:= center p f i s.l.x (postcard s.info t,0,s.src)
   change (u:ℝ) ≤ g.v ∧ g.v ≤ (u:ℝ)+1 at hg
   have hp:g.v=(2:ℝ)^t*(v/massB i s.d):=by
       unfold g center; simp only [postcard,Wire.eq,Coin.mul0,Coin.ofv,Coin.inv0,hv,scalen ha,
                div_eq_mul_inv]; push_cast
       rw [min_eq_right (by exact_mod_cast hz)]
   rw [hp] at hg
   rw [abs_le]; unfold u at hg; constructor <;>linarith

end Brick
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset

namespace Lyric

lemma cost_hi {p:Lyric}{c:ℕ}(hc:1 ≤ c):1 ≤ p.cost c:= by
   have hp (i:ℕ): 1 ≤ powder i:=by unfold powder; omega
   cases p with
   | solo=> exact hp _
   | use=> exact hc
   | duet=> exact hp _
   | heap b=> cases b <;> exact hp _

lemma Lethe.bnd {p c T s f V}(h:Lethe p c T s f V):
    |V|  ≤  massB f.weight s.d:= by
   induction h with
   | byear he=> exact amplitude he
   | played _ _ hb=> exact hb
   | doo _ _ _ he _ _=> exact he
   | @little s q f V b h he hg ih=>
     let X:=massB f.weight s.d
     have hp:0 ≤ X:= (mass0 ..).le
     have hi (i:ℕ)(e:i∈q.S s):|V i| ≤ X:=ih i e
     cases b
     · rw [ite_eq_right (by simp),abs_of_nonneg (rank_nn ..)]; exact rank_le hp
                              (fun i e=>le_trans (le_abs_self _) (hi _ e))
     · simp only [weight,ite_true, if_true]
       refine le_trans (abs_sum_le_sum_abs ..) ?_
       apply le_trans (b:=∑ i ∈ q.S s,X) (sum_le_sum hi)
       simp only [Branch.S, sum_const,card_range,nsmul_eq_mul]
       have hr:(q.n.f s.l.x s.info:ℝ)< massB q.e s.d:=by unfold massB; exact_mod_cast he
       rw [mass_mul]
       unfold X at *; nlinarith

end Lyric
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset
namespace Bid
variable(p:Bid)
lemma fixedjoint {s:Port}{k i j o e c H f g V X w b} (h: Align s k) (he:p.Fit e i j) (hc:1 ≤  c)
   (h1:s.Feeds f c (H+(e+i+j+6)*s.d) w (V/massB i s.d))(h2:s.Feeds g c (H+(e+i+j+6)*s.d) b (X/massB j s.d))
   (hv:|p.truef V X| ≤ massB o s.d) :
   let q:=p.uPair k i j o e f g
   s.Feeds q.cooked (powder (Oven.price (joinCost e i j c))) H (q.out s (fun t _=> if t then w else b)) (p.truef V X /massB o s.d):= by
   have ha:=amplitude (p:=s) (v:=V) (f:=f) (i:=i) (T:=H+(e+i+j+6)*s.d) (c:=c) ⟨w,h1⟩; have hb:=amplitude (p:=s) (v:=X) (f:=g) (i:=j) (T:=H+(e+i+j+6)*s.d) (c:=c) ⟨b,h2⟩
   let d:=s.d; have hd:1 ≤ s.d:=h.1.1
   let q:=p.uPair k i j o e f g
   let f0:Rill.EV:=fun t _=> if t then V/massB i d else X/massB j d
   let g0:Rill.DW:=fun t _=> if t then w else b
   let C:=joinCost e i j c
   have hC:C≥100∧ c ≤ C:=by unfold C joinCost; omega
   have hM : q.P.margin.f s.l.x s.info=(e+i+j+6)*s.d:=by simp [q,uPair,h.2.1]
   have he0:q.P.Thaw s C H g0 f0:=by
      refine ⟨hC.1,h.1,?_,?_,?_⟩
      · rw [hM]; unfold C joinCost; exact Nat.mul_le_mul_right s.d (by omega)
      · intro b; change 1<2^(C*s.d); have hz:=growing (C*s.d); nlinarith
      intro b i hi; cases b
      · have hu: q.P.scans false=g:=by simp [q,uPair]
        rw [hu, Oven.ext,hM]; exact fewer h2 hc hC.2 le_rfl
      · have hu:q.P.scans true=f:=by simp [q,uPair]
        rw [hu,Oven.ext,hM]; exact fewer h1 hc hC.2 le_rfl
   have hl : q.Lip s (massB (e+i+j) s.d) (p.truef V X/massB o s.d) f0:=by
      refine ⟨by rw [abs_div,abs_of_pos (mass0 ..)]; exact (div_le_one (mass0 ..)).2 hv,
           mass1 ..,?_,fun x y hs hz=>?_⟩
      · rw [hM]; let n:=e+i+j
        change massB n s.d*4*3 ≤ massB (n+6) s.d
        rw [mass_mul n 6]; have hh : 12  ≤ massB 6 s.d:=by
           unfold massB
           calc
              (12:ℝ)  ≤  2^(6:ℕ):=by norm_num
              _ ≤ _:=pow_le_pow_right₀ (by norm_num) (by omega)
        have hp:=mass0 n s.d; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hp.le
      · have hx:q.tally s f0 true=V/massB i s.d:=by simp [q,Meld.tally,Oven.labels,uPair,f0,d]
        have ht:q.tally s f0 false=X/massB j s.d:=by simp [q,Meld.tally,Oven.labels,uPair,f0,d]
        rw [hx] at hs; rw [ht] at hz; rw [hx,ht]
        simp only [q,uPair,remote,Coin.mul0,Coin.inv0,he.goodC,scalen h,← div_eq_mul_inv]
        exact behold _ hd _ _ _ _ he ha hb hs hz
   exact q.stream s he0 hl
end Bid
namespace Branch
variable (p:Branch)

lemma leased {s:Port}{V H c i f w}(h:p.Faith s i V c H f w)(hc:1 ≤ c)(ho:s.OK):
    s.Feeds (p.bowl f).poll (powder (Survey.priceB (c+p.e+100))) H
       (fun t=> (rankN (p.S s) (fun j=>(w j t).toNat) (p.key s):ℤ)) ((rank (p.S s) V (p.key s))/massB i s.d):=by
   classical
   let u:=p.bowl f
   let W:= fun (j:ℕ)=> V j/massB i s.d
   have hz : u.Clue s (c+p.e+100) H W w:= by
      refine ⟨by omega,ho,?_ ,fun j hj=>fewer (h.tick j (mem_range.2 hj)) hc (by omega) le_rfl⟩
      apply h.cheaply.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two ?_)
      gcongr; omega
   let v:=massB i s.d
   have hs:rank (p.S s) W (p.key s)=rank (p.S s) V (p.key s)/v:=by
      have hm:W=(fun j=>v⁻¹*V j):=funext fun _=> by unfold v W; ring
      rw [hm,scaled_rank (by unfold v; positivity)]; ring
   rw [← hs]; exact hz.tasked
lemma poems {s:Port}{V H c i f k tapes}
   (h:p.Faith s i V c (H+p.reserve*s.d) f tapes)(hc:1 ≤ c)(ho:Align s k) :
   let u:=p.collect f k i
   s.Feeds u.cooked (powder (Oven.price (p.foldC c))) H (u.out s (fun _ j=>tapes j)) ((∑ j∈p.S s, V j)/massB (i+p.e) s.d):=by
   classical
   let u:=p.collect f k i
   let C:=p.foldC c
   let o:=i+p.e
   let D:=massB i s.d
   let B:=massB o s.d
   have hA:0<D:=mass0 i s.d
   have hB:0<B:=mass0 o s.d
   let W:Rill.EV:= fun b j=> V j/D
   have hk:C≥p.reserve∧C≥100∧ c ≤  C:=by unfold C reserve foldC; omega
   have hN(q:Bool) : u.P.labels s q  ≤  p.n.f s.l.x s.info := by cases q <;> simp [Oven.labels,u,collect]
   let w:DW:=fun _ j=>tapes j
   have hw(b:Bool)(j) (ht:j<u.P.labels s b): (u.P.rel s b j).Feeds (u.P.scans b) c (H+p.reserve*s.d) (w b j) (W b j):=
            h.tick j (mem_range.2 (ht.trans_le (hN b)))
   have he0:u.P.margin.f s.l.x s.info=p.reserve*s.d:= by
         simp [u,collect,reserve,ho.2.1]
   have he:u.P.Thaw s C H w W:=by
      refine ⟨hk.2.1,ho.1,by rw [he0]; exact Nat.mul_le_mul_right _ hk.1,?_,?_⟩
      · intro b; apply lt_of_le_of_lt (hN b)
        apply h.cheaply.trans_le
        exact Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_right _ (by unfold C foldC; omega))
      intro b i h; unfold Oven.ext; rw [he0]; exact fewer (hw b i h) hc hk.2.2 le_rfl
   let m:=p.n.f s.l.x s.info
   let v:=∑ j∈p.S s, V j
   have hi(Den):0 < massB Den s.d:= mass0 ..
   have hb:B=D*massB p.e s.d:= mass_mul ..
   have hr:m < massB p.e s.d:= by unfold massB; exact_mod_cast h.cheaply
   have hl : u.Lip s 1 (v/B) W:=by
     refine ⟨?_,le_rfl,?_,fun x y hx hy=>?_⟩
     · rw [abs_div,abs_of_pos hB,div_le_one hB]
       apply le_trans (abs_sum_le_sum_abs .. )
       have hz:∑ j∈p.S s, |V j| ≤  ∑ _∈p.S s,D:=by
            exact sum_le_sum fun j hz=>amplitude (p:=p.port s j) (i:=i) (f:=f) (c:=c)
                         (T:=H+p.reserve*s.d) ⟨tapes j,h.tick j hz⟩
       apply hz.trans; simp [S,m] at *
       rw [hb]; nlinarith
     · rw [he0]; simp [u,collect,Oven.labels,m] at *
       unfold reserve; rw [add_mul,pow_add]; unfold massB at hr
       have hv: (16:ℝ)  ≤  (2:ℝ)^(6*s.d):=calc
          _  ≤  (2:ℝ)^(6:ℕ):=by norm_num
          _  ≤  _:=pow_le_pow_right₀ (by norm_num) (by have := ho.1.1; omega)
       have hp := mass1 p.e s.d; unfold massB at hp
       nlinarith
     have hx0:u.tally s W true=v/D:=by
       simp only [v,D,W,u,collect,Meld.tally,S,Oven.labels,ite_true, if_true,sum_div]
     rw [hx0]
     simp only [u,collect,Coin.mul0,Coin.inv0,scalen ho,← div_eq_mul_inv,one_mul]
     change |x.v*D/B - v/B|  ≤  |x.v-v/D| +_
     apply le_trans _ (le_add_of_nonneg_right (abs_nonneg _))
     have hx1:x.v*D/B-v/B=(x.v-v/D)* (D/B):= by field_simp
     rw [hx1,abs_mul,abs_of_nonneg (by positivity : 0 ≤  D/B)]
     apply mul_le_of_le_one_right (abs_nonneg _)
     apply (div_le_one hB).2
     have hz0:=mass1 p.e s.d; nlinarith
   exact u.stream s he hl
end Branch
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Relay
open Counter
namespace Cog
variable (q:Cub ℕ ℕ)

lemma renameR {l c b d n p a u} (h:Lot.Mane l c b d n p a u){x:ℕ} (e:q.f l.x x=n):
   Lot.Mane l c b d x (ren q p) a u:= by
    induction h
    · rename_i he hf hg
      apply Lot.Mane.edit _ hf hg
      simp only [stampT,repx,e]; exact he
    · rename_i eh ek hl hi hm hp
      refine .toss ?_ ?_ hl hi hm hp
      · simp only [stampT,repx,e]; exact eh
      simp only [outerQ,e]; exact ek
    · exact .seq (by assumption) (by assumption)
    · apply Lot.Mane.yes _ (by assumption)
      simp only [stampT,repx,e]; assumption
    · apply Lot.Mane.no _ (by assumption)
      simp only [stampT,repx,e]; assumption
    · apply Lot.Mane.more _ (by assumption) (by assumption)
      simp only [stampT,repx,e]; assumption
    · apply Lot.Mane.stop _ (by assumption)
      simp only [stampT,repx,e]; assumption

end Cog
namespace Lot
lemma Mane.rise {l c q w t p d a b}(h:Mane l c ⟨w,t⟩ d q p a b){H}(he:t≤H):
    Mane l c ⟨w,H⟩ d q p a b:=by
   have h1(i j k:ℕ):span c k t i j → span c k H i j:= fun e=>
      le_trans e (Nat.add_le_add_right (Nat.mul_le_mul_left c he) _)
   have hh(a)(e:l.state c ⟨w,t⟩ a):l.state c ⟨w,H⟩ a:=⟨e.1,h1 _ _ _ e.2⟩
   have hg(a q:ℕ)(e:l.jump c ⟨w,t⟩ d a q):l.jump c ⟨w,H⟩ d a q:=⟨e.1,h1 _ _ _ e.2⟩
   induction h
   · exact .edit (by assumption) (hh _ ‹_›) (hh _ ‹_›)
   · rename_i he hf hk hl he0 ho
     exact .toss he hf (hh _ hk) (hh _ hl) (hg _ _ he0) ho
   · exact .seq (by assumption) (by assumption)
   · exact .yes (by assumption) (by assumption)
   · exact .no (by assumption) (by assumption)
   · exact .more (by assumption) (by assumption) (by assumption)
   · exact .stop (by assumption) (hh _ ‹_›)

end Lot
end ExactDerandomization.Relay

end

section

/-! Scratch-control algebra. -/
namespace ExactDerandomization.Fret
open Relay Counter Rill

lemma punctspan {p:Port}{c v t}(hc:Punct p c v) (ht:1 ≤ c) :
   span c p.d t t (lb v+1):=by
   unfold Punct span at *
   nlinarith [Nat.mul_le_mul_right p.d (show c ≤ c*c by nlinarith)]
lemma plight {p:Port}{c v t}(hc:Punct p c v) (hp:p.OK)(ht:1 ≤ c):
    p.l.state c ⟨p.w,t⟩ (p.s v):= by
   refine ⟨hp.2.2,movespan ?_ hp.2.1⟩
   have h:=punctspan hc ht (t:=t); unfold span at *; dsimp; omega
lemma punct0 {p:Port}(h:p.OK) {c}(ht:2 ≤ c): Punct p c 0:= by
   unfold Punct; rw [lb_zero]; have he:=h.1; nlinarith
namespace Cargo

lemma expands {p:Port}{c q t x y}(h: p.comp 0 c q x y):
   p.comp t c (Cog.ren ⟨_,stripK⟩ q) x y :=
    (Cog.renameR ⟨_,stripK⟩ h (by simp [strip,postcard])).rise (Nat.zero_le _)

end Cargo
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset

/-! Uniform simultaneous assurance across all permitted catalytic windings. -/

namespace Seats
variable (s:Seats)
lemma has_home {s} (h:hasOK s):s.head.OK:=h _ s.hm
lemma rocks {s k} (h:stable s k):s.hasOK := fun x hx=>(h x hx).1

lemma maxv {s c T i f V}(h: band s c T i f V): |V| ≤ massB i s.d:= by
    obtain ⟨w,h⟩:=h; exact amplitude (p:=s.head) (c:=c) (T:=T) (i:=i) (f:=f) ⟨w,h _ s.hm⟩
lemma flex {s c T i f V}(h:band s c T i f V) {D H}(he:1 ≤ c)(hk:c≤D)(hh:H≤T):band s D H i f V:=by
    obtain ⟨w,h⟩:=h; exact ⟨w,fun x hx=> fewer (h x hx) he hk hh⟩
lemma located {s p i c H f V} (h: full s p V i c H f):∃ w,∀ x,s.pass0 x→ p.Faith (s.seat x) i V c H f w:=by
    classical
    have he(j):∃ w,∀ x,s.pass0 x → ∀ e:j∈s.freq p,
          ((s.bench p j).seat x).Feeds f c H w (V j/massB i s.d):=by
       by_cases hi:j∈s.freq p
       · obtain ⟨w,h1⟩:=h.2 j hi; exact ⟨w,fun x hx _=> h1 x hx⟩
       exact ⟨fun _=>0,fun _ _ hz=> (hi hz).elim⟩
    choose w hw using he
    exact ⟨w,fun x hx=>⟨h.1,fun j e=>hw j x hx e⟩⟩
lemma leasedD {s p i c H f V} (h:full s p V i c H f) (hc:1 ≤ c)(he:hasOK s):
     s.band (powder (Survey.priceB (c+p.e+100))) H i (p.bowl f).poll (rank (s.freq p) V (p.key s.head)):= by
    obtain ⟨w,h⟩:=located h
    exact ⟨fun t=> rankN (s.freq p) (fun j=>(w j t).toNat) (p.key s.head), fun x hx=>
             p.leased (h x hx) hc (he x hx)⟩
lemma rhymeD {s:Seats}{p i c H f V k} (h:s.full p V i c (H+p.reserve*s.d) f) (hc:1 ≤ c)(he:stable s k):
     s.band (powder (Oven.price (p.foldC c))) H (i+p.e) ((p.collect f k i).cooked) (∑ j∈s.freq p,V j):=by
    obtain ⟨w,h⟩:=located h
    exact ⟨(p.collect f k i).out s.head (fun _ j=>w j),fun x hx=> p.poems (h x hx) hc (he x hx)⟩
lemma duetD (p:Bid){s:Seats}{k i j o e c H f g V X} (h:stable s k)(he:p.Fit e i j)(hc:1≤ c)
    (h1:s.band c (H+(e+i+j+6)*s.d) i f V)(h2:s.band c (H+(e+i+j+6)*s.d) j g X)
    (hv:|p.truef V X| ≤ massB o s.d):
    s.band (powder (Oven.price (Bid.joinCost e i j c))) H o (p.uPair k i j o e f g).cooked (p.truef V X):=by
    obtain ⟨w,h1⟩:=h1; obtain ⟨b,h2⟩:=h2
    exact ⟨(p.uPair k i j o e f g).out s.head (fun t _=> if t then w else b),
            fun x hx=> p.fixedjoint (h x hx) he hc (h1 x hx) (h2 x hx) hv⟩

lemma avis {s:Seats}{c b q t v i f g} (h: rite s c q b)
    (ha:b=0→s.band c t i g v)(hb:b≠0→s.band c t i f v):
    s.band c t i (Cargo.choose q g f) v:=by
    by_cases hz:b=0
    · obtain ⟨w,hA⟩:=ha hz
      refine ⟨w,fun x hx=>?_⟩
      obtain ⟨ha,ht⟩:=hA x hx
      refine ⟨ha,⟨fun k hk=>?_⟩⟩
      have hc:=Cargo.expands (p:=s.seat x) (h x hx) (t:=k)
      have he:=ht.digits k hk
      refine .seq hc (.yes (show decide (b=0)=true by simp [hz]) (.seq ?_ he))
      exact etches _ _ (i:=b) rfl hc.spots.2 he.spots.1
    obtain ⟨w,hA⟩:= hb hz
    refine ⟨w,fun x hx=>?_⟩
    obtain ⟨ha,ht⟩:=hA x hx
    refine ⟨ha,⟨fun k hk=>?_⟩⟩
    have hc:=Cargo.expands (p:=s.seat x) (h x hx) (t:=k)
    have he:=ht.digits k hk
    refine .seq hc (.no (show decide (b=0)=false by simp [hz]) (.seq ?_ he))
    exact etches _ _ (i:=b) rfl hc.spots.2 he.spots.1

end Seats

namespace Lyric
open Seats

lemma sing {p c T s f V}(h:Chor p c T s f V)(hc:1 ≤ c) {H:ℕ} (he:H+f.tail*s.d≤T):
     s.band (f.cost c) H f.weight (choir p f) V := by
   induction h generalizing H with
   | @byear s i q v h=> apply flex h hc le_rfl; exact (Nat.le_add_right ..).trans he
   | @played s i f v h hl hz hb=>
     refine ⟨Brick.tapeR p f i s.head,fun x hx=>?_⟩
     have ht:Brick.tapeR p f i (s.seat x)=Brick.tapeR p f i s.head:=by
         funext j; unfold Brick.tapeR Brick.center
         simp only [postcard,dec_round]
         change Coin.floor0 (Coin.mult _ (Coin.mult (f.f s.l.x (s.info,x)) _)) =
                      Coin.floor0 (Coin.mult _ (Coin.mult (f.f s.l.x (s.info,s.head.src)) _))
         rw [hz x hx,hz _ s.hm]
     rw [← ht]
     have hp:H≤T :=(Nat.le_add_right ..).trans he
     exact Brick.each0 p f i (s.seat x) H (h x hx) ((Nat.pow_le_pow_right Nat.zero_lt_two hp).trans hl)
                      (congrArg Coin.v (hz x hx)) hb
   | @doo s i j A B u o h h1 h2 h3 ia ib=>
     let z:=pulse i.weight j.weight
     let v:= H+z*s.d
     have hp:v+max (tail i) (tail j)*s.d ≤ T:=by
          change H+(z+max i.tail j.tail)*s.d ≤ T at he
          unfold v; rwa [add_mul,← add_assoc] at he
     have hi : v+(tail i)*s.d ≤ T := by
         apply le_trans _ hp
         gcongr; exact le_max_left ..
     have hj : v+(tail j)*s.d ≤ T:=by
         apply le_trans _ hp
         gcongr; exact le_max_right ..
     apply duetD u.ration h (u.legit ..) ((cost_hi (p:=i) hc).trans (le_max_left ..)) _ _ h3
     · exact flex (ia hi) (cost_hi hc) (le_max_left ..) le_rfl
     exact flex (ib hj) (cost_hi hc) (le_max_right ..) le_rfl
   | @little s q f V b h hz hf ih=>
     have hp:s.full q V f.weight (f.cost c) (H+(if b then q.reserve else 0)*s.d) (choir p f):= by
         refine ⟨hz,fun j hj=>ih j hj ?_⟩
         unfold tail at he; rwa [add_mul,← add_assoc] at he
     cases b
     · simp only [choir,cost,weight,Bool.false_eq_true,ite_false, if_false]
       simp only [Bool.false_eq_true,ite_false, if_false,zero_mul,add_zero] at hp
       exact leasedD hp (cost_hi hc) (rocks h)
     simp only [choir,cost,weight,ite_true, if_true]
     exact rhymeD hp (cost_hi hc) h

lemma Chor.nominal {p c T s f V}(h:Chor p c T s f V):Lethe p c T s.head f V:=by
    induction h with
    | @byear s r f V h=>
      obtain ⟨w,h⟩:=h; exact .byear ⟨w,h _ s.hm⟩
    | @played s i f v h e hz hb=>
      have hu:f.f s.l.x (s.info,s.head.src)=v:=hz _ s.hm
      subst v; exact .played (stable_home h) e hb
    | doo h _ _ hi ih ik=> exact .doo (stable_home h) ih ik hi
    | little h he _ hi=> exact .little (stable_home h) he hi
lemma Chor.minuet {p c T s i j A B}(h:Chor p c T s i A)(e:Chor p c T s j B) (hs:stable s p)(op:Doop):
    Chor p c T s (bi op i j) (op.val A B):=
   .doo hs h e (op.geom _ _ s.d (stable_home hs).1.1 h.nominal.bnd e.nominal.bnd)

end Lyric
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset

namespace Seats
lemma higher {s c t q x y i} (h:hear s t c q x y)(hp:1 ≤ c)(he:c ≤ i):hear s t i q x y:=
   fun x hx=>(h x hx).mono he hp
lemma pointed0 {s c v k} (hp:hasOK s) (he:2 ≤ c)(ht:Punct s.head c v)(hz:Punct s.head c k):
   s.hear 0 c (etch (α:=ℕ) (fun _ _=>k) (Kn.fix _)) v k:=fun x hx=>
   etches _ _ (i:=v) rfl (plight ht (hp x hx) (by omega)) (plight hz (hp x hx) (by omega))
lemma blankD {s c}(h:hasOK s)(he:2 ≤ c):s.rite c nothingX 0:=
   pointed0 h he (punct0 (has_home h) he) (punct0 (has_home h) he)

lemma steer {s c z q f g b} (h:rite s c q z)
    (ha:z=0→s.rite c f b)(hb:z≠0→s.rite c g b):
    s.rite c (Cargo.choose q f g) b:=by
   intro x hx
   have hu:=Cargo.expands (p:=s.seat x) (h x hx) (t:=0)
   by_cases he:z=0
   · have hz:=ha he x hx
     exact .seq hu (.yes (show decide (z=0)=true by simp [he])
             (.seq (etches _ _ (i:=z) rfl hu.spots.2 hz.spots.1) hz))
   have hz:=hb he x hx
   exact .seq hu (.no (show decide (z=0)=false by simp [he])
            (.seq (etches _ _ (i:=z) rfl hu.spots.2 hz.spots.1) hz))

end Seats

open Seats

end ExactDerandomization.Fret

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_CompressionPrograms
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.SiteX.Studio.stalk _root_.OAI.ExactDerandomization.Sub.decname
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Programs implementing sparse endpoint pools and row compression.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Reed
open Counter Relay Rill Fret Buf Analysis Hie At Finset Seats
open Poolx
lemma spread {s:Seats}{p} (h:s.stable p)(i j):(film s i j).stable (campk p):=by
    intro x hx; have he:=h x hx
    refine ⟨he.1,?_,?_⟩
    · change p.height.f _ (dec (enc ((s.info,i,j):Stool)):Stool).1=_
      rw [dec_round]; exact he.2.1
    change p.bank.f _ (dec (enc ((s.info,i,j):Stool)):Stool).1=_
    rw [dec_round]; exact he.2.2
lemma spanFilm {s:Seats}{p H}(h:Live s.head p H)(i j): Live (film s i j).head (campk p) H:=by
    change (2:ℕ)^H  ≤  p.store.f _ (dec (enc ((s.info,i,j):Stool)):Stool).1
    rw [dec_round]; exact h

end ExactDerandomization.Reed

end

section

namespace ExactDerandomization.Reed
open Counter Relay Rill Fret Buf Analysis Hie At Finset Seats Poolx Board
open Fret.Lyric

namespace Lu
noncomputable section
namespace Standard
variable {s p T}(h:Standard s p T)
include h
lemma shins(c i n:ℕ) (he:(n:ℝ) ≤ massB i s.d) : Chor p c T s (son n i) (n:ℝ):=by
    have hp : (Coin.ofZ n).v=(n:ℝ):=by simp
    rw [← hp]; apply Chor.played h.st h.he (fun x _=> rfl)
    rw [hp,abs_of_nonneg (by positivity)]; exact he
lemma rove (c n):Chor p c T s (kohn n) (n:ℝ):=h.shins c n n (swellB (stable_home h.st).1.1).le
lemma sil {c}: Chor p c T s zeroE 0:=by
    convert h.shins c 0 0 (by simp [massB]) using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num)
variable {c f g x y}
lemma up0 (he:Chor p c T s f x) (hg:Chor p c T s g y):Chor p c T s (Lu.sup f g) (max x y):=
     he.minuet hg h.st .greater
lemma lo0 (he:Chor p c T s f x) (hg:Chor p c T s g y):Chor p c T s (Lu.inf f g) (min x y):=
     he.minuet hg h.st .lesser
lemma additions (he:Chor p c T s f x) (hg:Chor p c T s g y): Chor p c T s (psum f g) (x+y):=
     he.minuet hg h.st .plus
lemma dubs (he:Chor p c T s f x) (hg:Chor p c T s g y): Chor p c T s (diff f g) (x-y):=
     he.minuet hg h.st .minus
lemma mult0 (he:Chor p c T s f x) (hg:Chor p c T s g y): Chor p c T s (times f g) (x*y):=
     he.minuet hg h.st .prod
lemma ring0 (he:Chor p c T s f x)(w)(hb:|x|  ≤  massB w s.d):Chor p c T s (reset f w) x:=by
    have ht:Doop.val .plus x 0=x:=add_zero _
    have hu:|Doop.val .plus x 0|  ≤  massB w s.d:=by rw [ht]; exact hb
    convert Chor.doo h.st he h.sil hu using 1 <;> first | (with_reducible_and_instances rfl) | (exact ht.symm)
end Standard
end
end Lu

end ExactDerandomization.Reed

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ConfigurationGraph
attribute [-instance] _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Uniform numerical encodings and finite configuration graphs of randomized machines.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Base

lemma wrap_lo {m a z} (h : a < m) : wrap m a z % m = a := by
  rw [wrap, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
lemma wrap_hi {m a z} (h : a < m) : wrap m a z / m = z := by
  rw [wrap,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h, Nat.zero_add]

lemma enc_dec (m d z : ℕ) : enc m (upper m d z) (dec m d z) = z := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih =>
    simp only [enc, upper,dec,Fin.cons_zero,Fin.cons_succ,ih,wrap, Nat.mod_add_div]

lemma dec_enc (m z : ℕ) {d : ℕ} (v : Vec d) (h : ∀ i, v i < m) :
    dec m d (enc m z v) = v ∧ upper m d (enc m z v) = z := by
  induction d with
  | zero => exact ⟨funext (fun i => Fin.elim0 i),rfl⟩
  | succ d ih =>
    obtain ⟨e,e'⟩ := ih (fun i=>v i.succ) (fun i=>h _)
    simp [enc,dec,upper,wrap_lo (h 0),wrap_hi (h 0),e,e']
    funext i; refine Fin.cases ?_ ?_ i <;> simp

lemma upper_le {a b} (m d) (h : a≤b) : upper m d a ≤ upper m d b := by
  induction d generalizing a b with
  | zero => exact h
  | succ d ih => exact ih (Nat.div_le_div_right h)

lemma wrap_bound {m a z k} (h : a < m) (e : z<k) : wrap m a z < m*k := by
  unfold wrap
  nlinarith

lemma enc_bound {m z k d} (e : z<k) (v : Vec d) (h : ∀ i, v i < m) :
    enc m z v < m^d * k := by
  induction d with
  | zero => simpa [enc] using e
  | succ d ih =>
    calc enc m z v < m*(m^d*k) := wrap_bound (h _) (ih _ (fun i=>h _))
         _ = _ := by ring

namespace R
variable {w h : ℕ}

lemma id_recov (m w h n) :
    (recov w h m n).id m = n := by
  unfold id recov wrap
  simp only [Nat.mod_add_div, enc_dec]

lemma recov_id {A : R w h} {m} (he : A.Small m) : recov w h m (A.id m)=A := by
  obtain ⟨_,hs,hi,ht⟩ := he
  have hl (z : ℕ) := dec_enc m z (fun i=> (A.tapes i).1) (fun i=> (ht i).1)
  have hr (z : ℕ) := dec_enc m z (fun i=> (A.tapes i).2) (fun i=> (ht i).2)
  have hin (z : ℕ) := dec_enc m z A.inp hi
  simp only [id, recov,(hr _).2,(hl _).2,(hin _).2,(hr _).1,(hl _).1,
    (hin _).1,wrap_hi hs,wrap_lo hs]

lemma id_lt {A : R w h} {m} (he : A.Small m) :
    A.id m < total w h m :=
  enc_bound (enc_bound (enc_bound (wrap_bound he.2.1 he.1)
    _ he.2.2.1) _ fun i=>(he.2.2.2 i).1) _ fun i=>(he.2.2.2 i).2

lemma recov_mono (m w h) (a b) (he : a≤b) :
    (recov w h m a).tm ≤ (recov w h m b).tm :=
  Nat.div_le_div_right (upper_le _ _ (upper_le _ _ (upper_le _ _ he)))

end R
end ExactDerandomization.Base

end

section

namespace ExactDerandomization.Base

namespace Source
variable {q w h : ℕ} (P : Source q w h)

lemma steps_to {x n b y} (h : P.next x n b = some y) :
    P.legal x (P.row x n) ∧ (P.row x n).tm<P.clock x ∧ P.legal x (P.row x y) ∧
      (P.row x n).step P.mach x b=P.row x y := by
  dsimp only [next] at h; split at h
  · rename_i he
    obtain rfl := Option.some.inj h
    unfold row at he
    simp only [row,ident, R.recov_id he.2.2.1]; exact ⟨he.1,he.2.1,he.2.2,trivial⟩
  · simp at h

lemma mem {x n} (h : P.legal x (P.row x n)) : n ∈ P.dom x := by
  have e := R.id_lt h.1
  simp only [row,R.id_recov] at e; exact Finset.mem_range.mpr e

lemma forward {x n b y} (e : P.next x n b = some y) : n < y := by
  by_contra! hy
  have hm := R.recov_mono (P.mrad x) w h y n hy
  have hk := congrArg R.tm (P.steps_to e).2.2.2
  simp only [row,R.step] at hk; omega

lemma S_nonneg (x n j) : 0≤ P.S x n j := by unfold S; positivity
lemma S_le (x n j) : P.S x n j ≤ 1 := by unfold S edge; split <;> split <;> norm_num

lemma S_pos {x n j} :
    0<P.S x n j ↔ P.next x n false=some j ∨ P.next x n true=some j := by
  unfold S edge; split <;> split <;> simp_all

open Finset
lemma avg_S (x n) (f) :
    P.avg x n f = ∑ j ∈ P.dom x, P.S x n j * f j := by
  let term (b : Bool) j : ℚ := if P.next x n b= some j then f j/2 else 0
  have he (b : Bool) : payoff f (P.next x n b)/2=∑ j∈P.dom x,term b j := by
    cases h : P.next x n b with
    | none => simp [term,payoff,h]
    | some j => simp [term,payoff,h,P.mem (P.steps_to h).2.2.1]
  have hk (j) : P.S x n j * f j= term false j + term true j := by
    unfold S edge term; split <;> split <;> norm_num <;> ring
  simp [avg,add_div,he,hk,sum_add_distrib]

lemma S_sub (x n) : ∑ j ∈ P.dom x, P.S x n j ≤ 1 := by
  have h := P.avg_S x n (fun _=>1)
  simp at h
  rw [← h]; unfold avg
  cases P.next x n false <;> cases P.next x n true <;> norm_num [payoff]

lemma dead {x n} (e : P.fin x n=true) (b) : P.next x n b = none := by
  simp only [fin,decide_eq_true_eq] at e
  simp [next,e.2.1]

lemma bounded (x k n) : 0≤P.potential x k n ∧ P.potential x k n ≤ 1 := by
  induction k generalizing n with
  | zero => unfold potential reward; split <;> norm_num
  | succ k ih =>
    cases h : P.fin x n with
    | true => simp [potential,reward,h,avg,P.dead h,payoff]
    | false =>
      have H (b) : 0 ≤ payoff (P.potential x k) (P.next x n b) ∧
            payoff (P.potential x k) (P.next x n b) ≤ 1 := by
        cases P.next x n b <;> simp [payoff, ih]
      have ht := H true
      have hf := H false
      simp [potential,reward,h,avg]
      constructor <;> linarith

lemma stable (x n k) (h : P.clock x ≤ (P.row x n).tm+k) :
    P.potential x k n=P.potential x (k+1) n := by
  induction k generalizing n with
  | zero =>
    have he (b) : P.next x n b=none := by
      simp only [Nat.add_zero] at h; simp [next,not_lt.2 h]
    simp [potential,avg,he,payoff]
  | succ k ih =>
    have he (b) : payoff (P.potential x k) (P.next x n b) =
                    payoff (P.potential x (k+1)) (P.next x n b) := by
      cases hb : P.next x n b with
      | none => rfl
      | some j =>
        apply ih
        have H := congrArg R.tm (P.steps_to hb).2.2.2
        simp only [R.step] at H
        omega
    change P.reward x n+ _=P.reward x n+_
    unfold avg; rw [he,he]

lemma pr_eq (x n) : P.pr x n=P.reward x n + P.avg x n (P.pr x) := by
  exact stable P x n (P.clock x) (by omega)

end Source
end ExactDerandomization.Base

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorInterfaces
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Typed estimator requests, traversal interfaces, and terminal configurations.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset

open Scheme

namespace Dome
variable (p:Dome)
lemma future {u}(h:p.won u 0):p.won u (p.high u):=(p.till ..).2 ⟨le_rfl,h⟩

open Rod

lemma Shape.bookB {p} (h:Shape p)(u v t): p.l.book (bell u v t)=⟨p.W u,t⟩:=by rw [h.strut,p.s.born]

end Dome
end ExactDerandomization.Chime

end

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset Scheme Glass.Rod
open Seats
namespace Dome
variable (p:Dome)

namespace Suite
variable {p:Dome}{u}(h:p.Suite u)
include h
/-- Issue after inserting a command in the main program. -/
lemma hired (f:ℕ)(t:ℕ)(hl:bell u f t ≤ p.F.limit){i b c}
    (he:1  ≤  c)(hh:c ≤ p.slope)
    (hg:Lot.Mane p.l c ⟨p.W u,t⟩ (p.D u) (bell u f t) p.l.P (0,i) b):
    p.talk (bell u f t) i b:= by
   refine (hg.mono hh he).issue ?_ hl h.shape.rateC
   rw [h.shape.bookB]

lemma descend {v:ℕ}(hk:p.W v+p.D u  ≤  p.W u): p.won v 0 ∧
                 p.high u+p.slope*p.D u ≤ p.high v:= by
   have h0:=p.future h.paid
   have hp:=Nat.mul_le_mul_left p.slope hk
   have hr:p.loadC v (p.high u+p.slope*p.D u) ≤  p.H:= by unfold won loadC at *; nlinarith
   obtain ⟨hz,hh⟩:= (p.till ..).1 hr; exact ⟨hh,hz⟩

lemma pull_shot {v:ℕ} (hk:p.W v+p.D u ≤ p.W u)(i t q)
     {c z:ℕ}(hz:Punct (p.chord u i q).head c z)(hm:1 ≤ c)(x:ℕ):p.l.jump c ⟨p.W u,t⟩ (p.D u) z (bell v x t):=by
   unfold Lot.jump; rw [h.shape.bookB v]
   dsimp only; refine ⟨hk,movespan (punctspan hz hm (p:=(p.chord u i q).head)) ?_⟩
   change p.D u ≤ _; omega

end Suite

/- virtual underlying p.chord, map info to hole for the external shot. -/
namespace Bullet
lemma past (p:Dome){u v q y:ℕ}{f:Cub ℕ ℕ}{c i:ℕ}
     (he : p.Suite u)(hm:2 ≤ c)(hz:i∈p.P)
     (hh:p.W v+p.D u ≤ p.W u)(hr:f.f p.x q=hole v y)
     (t b j:ℕ)(h1:j∈p.P)(ht:Punct (p.chord u i q).head c b)
     {a a':Pane}(ha:p.r.proper a)(ha':p.r.proper a')
     (hv:p.talk (bell v y t) (glove a i) (b,glove a' j)):
    Lot.Mane p.l c ⟨p.W u,t⟩ (p.D u) (postcard q t) (snap f)
            (0,glove a i) (b,glove a' j):=by
   let sr (a:Pane)(j:ℕ):=(p.chord u j q).seat (glove a j)
   have hph (j) (e:j∈p.P)(a)(ha:p.r.proper a):(sr a j).OK:=he.pit e q (glove a j) ⟨a,ha,rfl⟩
   apply Lot.Mane.toss (q':=bell v y t) (a':=(b,glove a' j)) _ rfl _ _ _ hv
   · change lookup f p.x _=_; simp only [lookup,postcard,dec_round,hr,bell]
   · exact plight (punct0 (hph i hz a ha) hm) (hph _ hz _ ha) (le_trans (by omega) hm)
   · exact plight (p:=sr a' j) ht (hph j h1 _ ha') (by omega)
   apply he.pull_shot hh i t q _ (by omega)
   exact punct0 (has_home (he.pit hz q)) hm

lemma copy (p:Dome){u v q y:ℕ}{f:Cub ℕ ℕ}{c i:ℕ}
     (he : p.Suite u)(hm:2 ≤ c)(hz:i∈p.P)
     (hh:p.W v+p.D u ≤ p.W u)(hr:f.f p.x q=hole v y)
     {t b:ℕ}(ht:Punct (p.chord u i q).head c b)(hv:p.swears (bell v y t) i b):
    hear (p.chord u i q) t c (snap f) 0 b:=by
   rintro x ⟨a,ha,rfl⟩
   exact past p he hm hz hh hr t b i hz ht ha ha (hv a ha)

lemma clef (p:Dome){u v q y:ℕ}{f:Cub ℕ ℕ}{c i:ℕ}
     (he:p.Suite u)(hm:roomS ≤ c)(hz:i∈p.P)
     (hh:p.W v+p.D u ≤ p.W u)(hr:f.f p.x q=hole v y)
     {H E S}(ht:S ≤ H){X:ℝ}(hv:p.Voice v i y H (E*p.D u) X):
   band (p.chord u i q) c S E (snap f) X:= by
   obtain ⟨w,hA,hv⟩:=hv
   refine ⟨w,fun x hx=>⟨⟨hA.1,fun t hg=> hA.2 t (hg.trans ht)⟩,⟨fun t hg=>?_⟩⟩⟩
   have he1:=safe_d hA (hg.trans ht)
   have hl : Punct (p.chord u i q).head c (enc (dsign w t)):=by
      unfold Punct; have hh : lb (enc (dsign w t)) ≤  lb capD:=lb_mono (slate_le _ he1)
      have hi:=he.well.1; change _+_ ≤  c*p.D u
      unfold roomS at hm; nlinarith
   exact copy p he (by unfold roomS at hm; omega) hz hh hr hl (hv t (hg.trans ht)) x hx

end Bullet
end Dome
end ExactDerandomization.Chime

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Fourth-root norms and integrated error estimates for the compressed estimator.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! Dyadic estimates, with nonnegative integer exponents only. -/
namespace ExactDerandomization.Est
noncomputable section
open Analysis At Hie Buf Finset

lemma exp_big (n : ℕ) : n+1≤2^n := by
   induction n with
   | zero=>simp
   | succ n ih=> rw [pow_succ]; omega

end
end ExactDerandomization.Est

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_HierarchicalEstimator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
The hierarchical estimator and its well-founded error induction.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! Analytical estimator over the hierarchy. -/
namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset

variable {n : ℕ} [Fact n.Prime]

namespace Scene
variable (v : Scene n)
lemma aligned (i) : (v.stage i).p=v.P := Prize.par ..

end Scene

end
end ExactDerandomization.Net

end

section

/-! The estimates as mathematical values by well-founded additive recursion.
There is no salt; the restoring implementation uses deterministic catalytic
endpoint equality. -/
namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset

variable {n : ℕ} [Fact n.Prime]

lemma vault {s : Scene n} (j i) (h : i<j) : rolls s j i=forecast s i := by
   induction j with
   | zero=>omega
   | succ j ih=>
     rw [rolls]; dsimp only; split
     · next he=>subst j; rfl
     · exact ih (by omega)

end
end ExactDerandomization.Net

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned
variable {n : ℕ} [Fact n.Prime] {s:Scene n} {M:ℕ} {r:Roll n} {T:Tonic s.P}

namespace Scene
variable (s:Scene n)
lemma mature (i) : s.stage (i+1)=(s.stage i).next n := rfl

end Scene
end
end ExactDerandomization.Net

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ProbabilityDecision
attribute [-instance] _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Conditioning at the initial configuration and deterministic separation of acceptance probabilities.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Stage
noncomputable section
open Hie Est At Analysis Buf Net Finset

namespace Raw
variable {q w h : ℕ} (P : Base.Source q w h) (x : Word) (u : Wares)

lemma honestly : (H P x u).Correct := by
   let Q:=H P x u
   change Q.Correct; refine ⟨?_,fun i=>?_,fun i=>?_,?_⟩
   · constructor
     · intro i j; change 0≤(P.S x i j:ℝ); exact_mod_cast (P.S_nonneg x i j)
     · intro i j; change (P.S x i j:ℝ) ≤1*rate 0; rw [rate0,one_mul]; exact_mod_cast P.S_le x i j
     · intro i; change ∑ j∈P.dom x,(P.S x i j:ℝ)≤ 1
       exact_mod_cast P.S_sub x i
     intro i j hi
     change 0< (P.S x i j:ℝ) at hi
     have he:=(P.S_pos (x:=x) (n:=i) (j:=j)).1 (by exact_mod_cast hi)
     have ht b (e : P.next x i b=some j): i∈P.dom x ∧ j∈P.dom x∧i<j :=
       ⟨P.mem (P.steps_to e).1,P.mem (P.steps_to e).2.2.1,P.forward e⟩
     rcases he with h|h <;> exact ht _ h
   · change 0≤(P.reward x i:ℝ); unfold Base.Source.reward; split <;> norm_num
   · have hp:=P.bounded x (P.clock x) i
     change (0:ℝ)≤ (P.pr x i:ℝ) ∧ (P.pr x i:ℝ)≤1
     unfold Base.Source.pr; exact_mod_cast hp
   ext i
   have ht:=P.pr_eq x i
   rw [P.avg_S] at ht
   change (P.pr x i:ℝ)= (P.reward x i:ℝ)+∑ j∈P.dom x,(P.S x i j:ℝ)*(P.pr x j:ℝ)
   exact_mod_cast ht

end Raw

variable {q w h n : ℕ} [Fact n.Prime]

namespace Matter
variable (m : Matter q w h n)
lemma cseq {p:m.w0.Proof} (he:m.ready p) {k : ℕ} (h:k≤ m.B) :
      (m.s.stage k).S ⊆ range (m.w0.levels m.B) := by
   have hk (j : ℕ) : (m.s.stage j).S ⊆ range (2^m.B*m.w0.p.M^j) := by
      induction j with
      | zero=>
        change range (m.P.size m.x) ⊆ range _
        simpa using range_mono he.2.1
      | succ j ih=>
        intro x hx
        rw [m.s.mature,Stg.next] at hx
        obtain ⟨y,hv,i,hu,rfl⟩:=repr_copy hx
        have hl:=mem_range.1 (ih hv)
        let M:=m.w0.p.M
        have hM:(m.s.stage j).p.M=M:=by rw [m.s.aligned]; rfl
        apply mem_range.2
        rw [hM]; rw [hM] at hu
        unfold radix; rw [pow_succ]
        change i+M*y<2^m.B*(M^j*M)
        nlinarith
   apply (hk k).trans (range_mono ?_)
   let M:=m.w0.p.M
   have he:M≤2^M:= le_trans (by omega) (exp_big M)
   change 2^m.B*M^k ≤ 2^((1+M)*m.B)
   rw [add_mul,pow_add,pow_mul,pow_mul]
   gcongr <;> first | omega | positivity | exact Nat.one_le_pow M 2 (by omega)
lemma lineup {p:m.w0.Proof} (he:m.ready p) : m.s.SetUp := by
   refine ⟨Raw.honestly ..,rfl,he.2.2.2.1,he.2.2.2.2,
        fun i hi=> le_trans (card_le_card (m.cseq he hi)) (by simp [s]),fun i hi=>?_,p.wind⟩
   apply (m.cseq he hi).trans (range_mono ?_)
   apply le_trans _ he.2.2.2.2
   change 2^m.w0.density m.B ≤ 2^(m.w0.top m.B+m.B+m.w0.density m.B+1)
   exact Nat.pow_le_pow_right (by omega) (by omega)

end Matter
end
end ExactDerandomization.Stage

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_FiniteFieldPrograms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Uniform prime-field enumeration and finite arithmetic for deterministic probability decisions.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Grain
open Relay Counter Rill Analysis Square Affine Env Wrap Finset

variable {n:ℕ} [Fact n.Prime]

namespace Print
set_option synthInstance.maxSize 4096
noncomputable section

omit [Fact (Nat.Prime n)] in
lemma rn (x:Page)(h:brief x n): ncard (den n x)=x:= by
   obtain ⟨⟨ht,hf⟩,hq,hz⟩:=h
   simp [ncard,den,vmap,ZMod.val_natCast,Nat.mod_eq_of_lt,ht,hf,hq,hz]
lemma built (x:Stamp)(h:on x n):∃ s:Channel n,badge s=x:=by
   obtain ⟨ha,hb,hk⟩:=h
   have hp : den n x.1 ≠0:= by
      intro he; apply hb; rw [← rn x.1 ha,he]; simp [ncard,vmap,Prod.ext_iff]
   exact ⟨(⟨den n x.1,hp⟩,den n x.2),by simp [badge,rn x.1 ha,rn x.2 hk]⟩
lemma fill (x:Issue)(h:revealed x n): ∃ s:Env n 0,issued s=x:=by
   rcases x with ⟨a,b,c⟩
   obtain ⟨u,rfl⟩:= built a h.1
   obtain ⟨v,rfl⟩:= built b h.2.1
   obtain ⟨w,rfl⟩:= built c h.2.2
   exact ⟨(u,v,w,(0:Salt 0)),rfl⟩

end
open Kn

end Print
end ExactDerandomization.Grain

end

section

namespace ExactDerandomization.Grain
open Relay Counter Rill Analysis Square Affine Env Wrap Finset
namespace Print
noncomputable section

variable {n:ℕ} [Fact n.Prime]
lemma valms (i:ℕ ) (x y:ZMod n): (x+(i:ZMod n)*y).val=ms n i x.val y.val:=by
    have he:(x+(i:ZMod n)*y)= ↑(x.val+i*y.val):=by simp
    rw [he,ZMod.val_natCast]; rfl
lemma nadd (i:ℕ ) (x y:V n): ncard (x+(i:ZMod n)•y)=mix n i (ncard x) (ncard y) :=
    Prod.ext (Prod.ext (valms ..) (valms ..)) (Prod.ext (valms ..) (valms ..))

lemma shoots (a:Channel n) (k i):
    shoot n k i (badge a)=true ↔ hit k (i:ZMod n) a := by
   unfold shoot badge hit vEval; dsimp only; rw [← nadd,decide_eq_true_eq]; simp [ncard,brief,barr,vmap,restr,each,and_assoc]

end
end Print
end ExactDerandomization.Grain

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorInstructions
attribute [-simp] _root_.OAI.ExactDerandomization.SiteX.Line.rolfe _root_.OAI.ExactDerandomization.SiteX.Line.rolff _root_.OAI.ExactDerandomization.Terrain.Stone.roleR
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Instruction encodings and resource parameters for the estimator.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Helix
open Counter Relay Rill Fret Chime Finset

/- Types used by the spine of the system. -/
variable {α} [Wire α]

namespace Age
lemma renewal {n i a b m j:ℕ}(he:m+slackT n a i ≤ n):
    weight m b j+slackT n a i  ≤  weight n a i:=by
    have h1:=(weights n a i).2
    have h2:=(weights m b j).2
    have h3:=Nat.mul_le_mul_right (slackT n a i) (show 64-a ≤ 64 by omega)
    omega
end Age
end ExactDerandomization.Helix

end

section

namespace ExactDerandomization.Helix
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage

namespace Foil
lemma rightV (q:Peek):faceV (bitV q):=by cases h:q.ask <;> simp [faceV,bitV,h]
end Foil
end ExactDerandomization.Helix

end

section

namespace ExactDerandomization.Helix
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage
open Foil Age
noncomputable section
variable {q w h:ℕ}(r:Rock q w h)
namespace Moon

lemma craned (x:Word) (a:ℕ) (he:Print.publish (r.n x) a=true):
   a ≤  hill0 r x:=by
   change decide _=_ at he; obtain ⟨hg,hx⟩:=of_decide_eq_true he
   obtain ⟨s,hA⟩:= Print.fill (dec a) hg
   have h0:=Print.boxbound s; rw [hA,hx] at h0
   exact h0.le.trans (by unfold hill0 WaresCap; omega)

lemma scouttop {v:Crt} (x) (hp:permit r.w (r.B x) (r.n x) v):
   enc v  ≤  topo r x:=by
   obtain ⟨a,⟨m,l⟩,⟨⟨i,u,k,t⟩,b,j,h1⟩,p⟩:=v
   let N:=hill0 r x
   have he:m ≤ M r x:= hp.2.1
   have hG:l<Period m a:= hp.2.2.1
   have hl:l ≤ m:= by
       unfold Period at hG
       split at hG
       · have hx:= Relay.lb_le_inc m; change l<Relay.lb m at hG; omega
       omega
   have hz:p ≤ N:= craned r x p hp.1
   let q:Scout:=((i,u,k,t),b,j,h1)
   have HH:a ≤ N∧ m  ≤  N :=by
       have hx: a ≤ 17:=by
         obtain ⟨⟨_,hj⟩,_⟩|⟨⟨_,hj⟩,_⟩:=hp.2.2.2
         all_goals dsimp only at hj
         · unfold Bob at hj
           change _ ∨ a=12∧ _ ∨ a=14 ∨a=15 ∨a=16∧_ at hj
           grind
         grind
       unfold N hill0; omega
   have hk : i ≤ N ∧ u ≤ N ∧ k ≤ N ∧ t ≤ N∧ b ≤ N∧ j ≤ N:=by
      let L:=roof r x
      rcases hp.2.2.2 with ⟨hs,ht⟩|⟨hs,ht⟩
      · obtain ⟨h1,h2,h3,h4,h5,h6⟩:=ht
        obtain ⟨ha,hb⟩:=hs.1
        change b<5 at ha; change b≠0∨j=0 at hb
        change i ≤ u at h2; change k ≤ t at h3; change u+m ≤ roof r x at h4; change t+m ≤ roof r x at h5
        change (aspect (b,j)).sane r.w.p i k at h6
        unfold N hill0
        interval_cases b <;> simp_all [aspect,Kind.sane] <;> omega
      obtain ⟨hg,hv,hU,ht⟩:=ht
      obtain ⟨ha,hb,hc,hd⟩:=hs.1
      change i ≤ u at hv; change u+m ≤ roof r x at hU; change t=0 at hc; change k=0 at hb; unfold N hill0
      change _∨b=6 at ha
      rcases ha with ha|ha
      · change b=5∧j=0 at ha; omega
      subst b; change i=u ∧ j< r.w.p.T at ht; omega
   obtain ⟨hk,hk1,hk2,hk3,hk4,hk5⟩:=hk
   have hsB:enc q ≤  enc (hill N):=by
      refine bead_mono (bead_mono hk (bead_mono hk1 (bead_mono hk2 hk3)))
                    (bead_mono hk4 (bead_mono hk5 (show enc h1  ≤  enc true from ?_)))
      cases h1 <;> decide
   exact bead_mono HH.1 (bead_mono (bead_mono HH.2 (hl.trans HH.2)) (bead_mono hsB hz))

end Moon
end
end ExactDerandomization.Helix

end

section

namespace ExactDerandomization.Helix
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Foil Age Moon Scheme Orbit
noncomputable section
open scoped Classical
namespace Night
variable {q w h:ℕ}(r:Rock q w h)(v:Tags)

lemma topo_hi (x P a) (he:(stageC r v x P).active a):a ≤ topo r x := by
    change decide _=true at he
    obtain h|⟨ht,hq⟩:= of_decide_eq_true he
    · rw [h]; omega
    rw [← hq]; exact scouttop r x ht

lemma cap_time (x P a t) (he:t  ≤  (stageC r v x P).high a):
     t  ≤  T r v x:=he.trans (Nat.sub_le ..)
lemma Orchestra (x P a i) (h:(stageC r v x P).active a)
    (he: lb i ≤  v.e*Age.D a): i  ≤  qlim r v x:=by
   change decide _=true at h
   apply (below i).le.trans
   unfold qlim; apply Nat.pow_le_pow_right (by omega)
   exact he.trans (by rw [mul_comm v.e]; refine Nat.mul_le_mul_right _ ?_
                      exact (licensedD r (of_decide_eq_true h)).2.trans (licensedW r (of_decide_eq_true h)))

lemma town (x a b z:ℕ)(h:a ≤ x) (hf:b ≤ z):hole a b ≤ hole x z:=bead_mono h hf
lemma launch (x P a c t) (he:(stageC r v x P).active a)(hb:c ≤ billQ r v x)(hh:t ≤ (stageC r v x P).high a):
    bell a c t  ≤  (stageC r v x P).F.limit:=by
    apply le_trans (town _ _ _ _ (town _ _ _ _ (topo_hi r v x P a he) hb) (cap_time r v x P a t hh))
    change bell (topo r x) (billQ r v x) (T r v x)  ≤  fRock r v x; exact Nat.le_add_right ..
lemma localC(x P a o i t)(hq:(stageC r v x P).active a)(h:lb i  ≤  v.e*Age.D a)
     (ho:o  ≤  32)(he:t ≤ (stageC r v x P).high a):
    post a o i t  ≤  (stageC r v x P).F.limit:=by
   apply launch _ _ _ _ _ _ _ hq _ he
   unfold billQ; dsimp only
   have hp:= Orchestra r v x P a i hq h
   exact le_trans (town _ _ _ _ ho hp) (by omega)
lemma pairbill (x P i j) (h:(stageC r v x P).dual i j)(b:Bool): (stageC r v x P).pulseQ i j b  ≤
                (stageC r v x P).F.limit:=by
   change decide _=true at h
   have hp: paired r v x (i,j):= of_decide_eq_true h
   let q:=stageC r v x P; change bell _ (idx b (Scheme.inside i) j) _  ≤  _
   obtain hh : licensed r x (cell i) ∧ Scheme.inside i  ≤  tiny r v ∧ j ≤ tiny r v:=by
       have hu:=hp.2; dsimp only at hu
       unfold tiny; split at hu
       · next hx=> exact ⟨Or.inl hx,by omega,by omega⟩
       obtain ⟨he,ht,h0,h1,h2⟩:=hu; exact ⟨he,by omega,by omega⟩
   apply launch r v _ P (cell i) _ 0 (decide_eq_true hh.1) _ (Nat.zero_le _)
   have hv : idx b (Scheme.inside i) j  ≤  idx true (tiny r v) (tiny r v):=
                         bead_mono (show enc b ≤ enc true by cases b <;> decide)
                                       (bead_mono hh.2.1 hh.2.2)
   unfold billQ; dsimp only; omega
end Night
end
end ExactDerandomization.Helix

end

section

namespace ExactDerandomization.Helix
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Foil Age Moon Night
open Glass.Rod
noncomputable section

namespace Torch
variable {q w h:ℕ}(r:Rock q w h)(v:Tags)
lemma housed(x:Word){a:Candle} (h:a.1.1 ≤  16)(ha:a.2.1.1  ≤  roof r x)(hk:a.2.1.2 ≤ roof r x)
   (hu:a.2.2.1.1 ≤ r.w.ell*M r x)(hz:a.2.2.1.2  ≤ 2^(planets r x*v.e))(hh:a.2.2.2  ≤ WaresCap r x):
    enc a ≤ wax r v x:=by
   exact bead_mono (bead_mono h (show enc a.1.2 ≤ enc true from by cases b:a.1.2 <;> decide)) (bead_mono (bead_mono ha hk)
                                                  (bead_mono (bead_mono hu hz) hh))
lemma litwax (x:Word)(p:Cone)(f:Candle)(b i)(he:i ≤ r.n x):
    (harp r v p).lit x (waxy f) i b=ray r x ((f,i),b):=by
    simp only [harp,Harp.lit,Harp.port,ray0,lamp]; simp [he]

end Torch
end
end ExactDerandomization.Helix

end

section

namespace ExactDerandomization.Helix.Was
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Foil Age Moon Scheme Orbit Night

noncomputable section
open scoped Classical
variable {q w h:ℕ}(r:Rock q w h)

lemma lower0(x b i j k)(hj:j<k)(hi:moon0 r x b i j):bright r x b i j < bright r x b i k:= by
   apply card_lt_card
   rw [Finset.ssubset_iff_subset_ne]
   refine ⟨by unfold bin0; gcongr,fun hn=>?_⟩
   have hp:j∈bin0 r x b i k:=mem_filter.2 ⟨mem_range.2 hj,hi⟩
   rw [← hn] at hp
   exact lt_irrefl _ (mem_range.1 (mem_filter.1 hp).1)
lemma equal0 (x b i j k)(hj:moon0 r x b i j)(hk:moon0 r x b i k)(he:bright r x b i j=bright r x b i k):
    j=k:=by
   rcases lt_trichotomy j k with h|h|h
   · have ht:=lower0 r x b i j k h hj; omega
   · exact h
   have ht:=lower0 r x b i k j h hk; omega

lemma fly_pair {x i z h v a b} (he:Flight r x i z a b)(hz:Flight r x i h a v):b=v∧ z=h:= by
    unfold Flight at he hz
    split at he
    · next hw=> simp only [hw,ite_true, if_true] at hz; grind
    next hn=> split at he
              · rename_i hw; simp only [hn,hw,ite_true, if_true,ite_false, if_false] at hz
                obtain ⟨_,_,hl,hR,hU⟩:=he
                obtain ⟨_,_,hp,hM,hB⟩:=hz
                have hs:=equal0 r x true a b v hl hp (by omega); subst b; exact ⟨rfl,by omega⟩
              next hm=>
                simp only [hn,hm,ite_false, if_false] at hz
                let M:=r.w.p.M; have hk : 0<M:=by have hh:=r.w.p.mOK; unfold M; omega
                dsimp only [radix] at *
                by_cases he0:i-3 < r.w.p.M
                · simp only [ite_eq_left he0] at *; grind
                simp only [ite_eq_right he0] at *
                obtain ⟨_,_,hA,hB,hE⟩:=he; obtain ⟨_,_,hs,hV,hU⟩:=hz
                unfold M at hk
                constructor <;> nlinarith
lemma fly_one {x i z u v b} (he:Flight r x i z u b)(hz:Flight r x i z v b):u=v:=by
    unfold Flight at he hz; let M:=r.w.p.M
    have hk :0<M:=by have hh:=r.w.p.mOK; unfold M;omega
    split at he
    · next hw=> simp only [hw,ite_true, if_true] at hz; grind
    next hn=> split at he
              · rename_i hw; simp only [hn,hw,ite_true, if_true,ite_false, if_false] at hz
                obtain ⟨_,_,hl,hR,hU⟩:=he; obtain ⟨_,_,hp,hM,hB⟩:=hz
                exact equal0 r x false b u v hl hp (by omega)
              next hm=>
                simp only [hn,hm,ite_false, if_false] at hz
                dsimp only [radix] at *
                by_cases he0:i-3 < r.w.p.M
                · simp only [ite_eq_left he0] at *
                  obtain ⟨_,_,_,hB⟩:=he; obtain ⟨_,_,_,hU⟩:=hz
                  unfold M at hk; nlinarith
                simp only [ite_eq_right he0] at *; grind

end
end ExactDerandomization.Helix.Was

end

section

namespace ExactDerandomization.Helix.Was
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Foil Age Moon Scheme Orbit Night Dome
noncomputable section
open scoped Classical
variable {q w h:ℕ}(r:Rock q w h)(v:Tags)

lemma travel(x i z s a b): stopped r x i z s a=some b ↔ map0 r x i z s a b := by
   let f(j):=lastP r x (walkq i z s a) j
   let n:=unitN r x (walkq i z s a)
   have he(j):f j=true↔ map0 r x i z s a j:=by simp [lastP,f]
   have ht(j)(h:n=j+1): f j=true:= (Prime.uniquely h).2
   have hs (h:n=0) : ∀ j < r.n x+1,f j=false:=Prime.unique_small.1 h
   unfold stopped; change (if n=0 then none else some (n-1))=_↔ _
   cases e:n with
   | zero=>
     simp only [ite_true, if_true,reduceCtorEq,false_iff]
     intro h
     have hg : b < r.n x+1:=by cases s <;> unfold map0 at h <;> unfold Flight at h <;> simp at h <;> omega
     have hh := hs e b hg
     simp [(he b).2 h] at hh
   | succ j=>
     have ha := (he j).1 (ht j e)
     simp only [Nat.succ_ne_zero,ite_false, if_false,Nat.add_sub_cancel,Option.some.injEq]
     refine ⟨fun ht=>ht ▸ ha,fun hv=>?_⟩
     cases s
     · exact fly_one r ha hv
     exact (fly_pair r ha hv).1

lemma decideWay (x i z b a w):
   wrapP r x (packB b i z,0,glove w a)=AtM (stopped r x i z b a) w a:=by
    unfold wrapP stopped; simp only [packB,bellV,idx,glove,dec_round,Dome.AtM]
    split<;> rfl

theorem motion (x:Word)(P:Cog)(Lt:6  ≤  v.slope)
    (hp:∀ b i j a m,Lot.Mane (stageC r v x P).l v.slope ⟨1,0⟩ 1 (packB b i j)
                      (basic r) a m →Lot.Mane (stageC r v x P).l v.slope ⟨1,0⟩ 1 (packB b i j) P a m)
    (i:ℕ):
    (stageC r v x P).Streams (atom i) (stopped r x i):=by
   let u:=stageC r v x P
   have he:=dawn r v x P 0 (Or.inl rfl) (by omega)
   have hC (a:ℕ)(h:a∈u.P)(b:Rod.Pane)(hh:u.r.proper b)(t:ℕ)(ht:t ≤ 1):
                         u.l.state v.slope ⟨1,0⟩ (t,glove b a) := by
      refine ⟨he.shape.account _ h b hh,?_⟩
      unfold span; dsimp only; have hm:lb t  ≤ 1:= lb_mono (y:=1) ht
      nlinarith
   have htop (z b a c)(h:stopped r x i z b a=some c):c∈ u.P:=by
      have he:=(travel r ..).1 h
      apply mem_range.2; cases b <;> simp only [map0,Flight,Bool.false_eq_true,ite_false, if_false,ite_true, if_true] at he
      · exact Nat.lt_succ_of_le he.1
      exact Nat.lt_succ_of_le he.2.1
   constructor
   · intro z hz a ha b w hw
     have ht:= decideWay r x i z b a w
     have hm : u.l.state v.slope ⟨1,0⟩ (AtM (stopped r x i z b a) w a) := by
        cases he:stopped r x i z b a
        · exact hC a ha w hw 0 (by omega)
        · next e=> exact hC e (htop z b a _ he) w hw 1 le_rfl
     have he0 : u.pulseQ (atom i) z b=packB b i z:=by
            unfold Dome.pulseQ; simp [u,stageC,Dome.s,Scheme.before,schedule,Orbit.location,
                                                packB,cell,Scheme.inside,atom,hole]
     change u.talk (u.pulseQ (atom i) z b) _ _
     rw [he0]
     have hi: Lot.Mane u.l v.slope ⟨1,0⟩ 1 (packB b i z) P (0,glove w a) _ :=
         hp b i z _ _ (Lot.Mane.edit ht (hC _ ha w hw _ (by omega)) hm)
     have hc := Night.pairbill r v x P (atom i) z hz b
     change u.pulseQ (atom i) z b ≤ u.F.limit at hc; rw [he0] at hc
     exact he.hired _ _ hc (by omega) (by change v.slope ≤ v.slope; exact le_rfl) hi
   · intro z _ a _ b w he
     refine ⟨htop _ _ _ _ he,?_⟩
     rw [travel]; rw [travel] at he; cases b <;> exact he
   intro i0 _ z hz j hj a b he hv
   rw [travel] at he hv; exact (fly_pair r he hv).2
end
end ExactDerandomization.Helix.Was

end

section

namespace ExactDerandomization.Helix.Mold
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Foil Age Moon Night
open Scheme Orbit Rod Torch
noncomputable section

variable {α} [Wire α]

variable {q w h:ℕ}(r:Rock q w h)(v:Tags)

variable (s:Stash) {l:Lot}
lemma seated {c b q d a y}(h:Lot.Mane l c b d q (codeRank r v s (who q)) a y){m:ℕ}(he:who q ≤ m):
    Lot.Mane l c b d q (visitMain r v s m) a y:=by
   induction m with
   | zero=> rw [Nat.eq_zero_of_le_zero he] at h; exact h
   | succ m ih=>
     by_cases hf:who q=m+1
     · rw [hf] at h
       exact .yes (show decide (who q=m+1)=true from decide_eq_true hf) h
     exact .no (show decide (who q=m+1)=false by simp [hf]) (ih (by omega))

lemma sizeR {i:Crt} (x) (ht: licensed r x (unitV i)):i.1 ≤ 17:=by
   rcases ht with h|⟨he,hx⟩
   · exact (Age.cpos i h).elim
   rw [show (dec (unitV i):Crt)=i from Wire.eq _] at he
   obtain ⟨⟨_,hm⟩,_⟩|⟨⟨_,hm⟩,_⟩:=he.2.2.2
   · unfold Bob at hm; grind
   grind

end
end ExactDerandomization.Helix.Mold

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorMachine
attribute [-simp] _root_.OAI.ExactDerandomization.Terrain.Stone.D _root_.OAI.ExactDerandomization.Terrain.Stone.W _root_.OAI.ExactDerandomization.Terrain.Stone.roleR
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
The finite estimator program and its instruction-level resource contracts.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.SiteX
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
noncomputable section

variable {q w h:ℕ}

namespace Line

variable (u:Line (q:=q) (w:=w) (h:=h))

namespace Chart
variable {u:Line (q:=q) (w:=w) (h:=h)}(h0:u.Chart)
include h0
lemma sc : u.plotM.SetUp:=by obtain ⟨p,h⟩:=h0.ok; exact u.m.lineup h
lemma e0 : u.D.Suite 0:= h0.draft (Or.inl rfl)

omit h0 in
lemma courseV {p:Peek}{s a j:ℕ} (x:Pool u.n):u.D.active (u.vecL p s a j x)↔
    s ≤ u.limitM ∧ j<Age.Period s a∧vecUnit u.w0 a s (bitV p)∧p.ready u.plotM s:=by
   unfold vecL; rw [(cred (u := u))]; unfold permit
   have he:¬rowUnit u.w0 a s (bitV p):= fun hv=> solely hv.1 (rightV p)
   have hp : testV u.w0 s u.B (roof u.r u.x) (bitV p) ↔ p.ready u.plotM s:=by
        unfold testV; rw [recovered]; cases p with | mk i u k => cases k <;> rfl
   simp only [Age.g,Age.styx,Age.env,u.poss,hp,he,false_and,true_and,false_or]

omit h0 in
lemma walls {a q}(he:u.D.active a)(hp:unitK q=a): who q ≤ 17:=by
   unfold who; rw [hp]; split
   · omega
   next ht=>
     obtain ⟨hs,hv⟩:= (((auth (u := u)) a).1 he).resolve_left ht
     apply Mold.sizeR _ u.x
     rw [Mold.unitV,show enc (uphold a)=a from hv]
     exact Or.inr ⟨hs,hv⟩
omit h0 in
lemma assigned {a q b c v i j}(he:u.D.active a)(hp:unitK q=a)
     (hx:Lot.Mane u.D.l c v b q (codeRank u.r u.v u.s (who q)) i j):Lot.Mane u.D.l c v b q u.prog i j:=
        seated u.r u.v u.s hx ((walls (u := u)) he hp)

end Chart
end Line
end
end ExactDerandomization.SiteX

end

section

namespace ExactDerandomization.SiteX
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX
noncomputable section
open scoped Classical
variable {q w h:ℕ}
namespace Line
variable (u:Line (q:=q) (w:=w) (h:=h))
lemma Launch {a}(he:u.D.active a) (i o t:ℕ)(hv:u.smallQ a i)(ho:o ≤ 32)(ht:t ≤ u.D.high a):
      post a o i t ≤  u.D.F.limit:= Night.localC _ _ _ _ _ _ _ _ he hv ho ht
namespace CageQ
variable (p:CageQ)

namespace Front
variable {u:Line (q:=q) (w:=w) (h:=h)}{p:CageQ}(he:Front u p)
include he
lemma awake {i} (hi:u.smallQ p.visN i):u.smallQ p.dataN i:=by
      unfold smallQ ConeX.wideQ at *; change _ ≤ u.eye.e*u.D.D p.visN at hi
      change _ ≤ u.eye.e*u.D.D p.dataN; rwa [he.grain]
lemma back0 {i} (hi:u.smallQ p.dataN i):u.smallQ p.visN i:=by
      unfold smallQ ConeX.wideQ at *; change _ ≤ u.eye.e*u.D.D p.dataN at hi
      change _ ≤ u.eye.e*u.D.D p.visN; rwa [← he.grain]

lemma point0(h0:u.Chart) (i:ℕ)(hp:u.smallQ p.visN i): u.eye.BaseX u.torch.p p.visN i:=by
    have hx:= h0.rent he.path
    have ht:u.eye.ear u.torch.p p.visN i=post p.dataN p.tagop i 0:=he.ear0 i
    refine ⟨he.baseC,⟨he.path,hx.well.1,hx.well.2,topo_hi _ _ _ _ _ he.path⟩,hp,?_,?_ ,?_ ,?_,he.tip⟩
    · exact highflex u.r u.x p.visN (of_decide_eq_true he.path)
    · rw [ht]; exact he.aloud i hp
    · rw [ht,bellT]
    unfold ConeX.less; rw [ht,bellU]; exact he.price

end Front

namespace Trace
variable {u:Line (q:=q) (w:=w) (h:=h)}{p:CageQ}
lemma caseM {x a f} (hA:Trace u p x a f)(i:ℕ)(hi:a i≠0)(hk:u.smallQ p.dataN i):
     u.eye.Pond u.torch.p p.visN i (a i) x (f i):=by
    have ht:=hA.road i hk; rw [ite_eq_right hi] at ht; cases ht
    assumption
end Trace
end CageQ

namespace Chart
variable {u:Line (q:=q) (w:=w) (h:=h)}(h0:u.Chart)
include h0
lemma bootsBasic (i:ℕ):u.D.Streams (Was.atom i) (Was.stopped u.r u.x i):=by
   apply Was.motion _ _ _ _ h0.above6
   intro b i j a m hp
   have hl:unitK (Was.packB b i j)=0:=bellU ..
   refine (Line.Chart.assigned (u := u)) h0.e0.stage hl ?_
   unfold who; rw [ite_eq_left hl]
   exact hp

omit h0 in
lemma voteRoot {i j} (hi:i  ≤  u.v.bonus)(hj:j  ≤  u.v.bonus):u.D.dual (Was.atom i) j:=by
     apply decide_eq_true
     unfold paired
     simp only [cell,Scheme.inside,Was.atom,hole,dec_round,ite_true, if_true]; exact ⟨True.intro,hi,hj⟩
lemma basic0 {i j x y:ℕ}(hm:Was.Flight u.r u.x i j x y)(hi:i ≤  u.v.bonus)(hj:j ≤ u.v.bonus):
     u.D.curve (Was.atom i) j true x=some y:=by
   have ht: u.n=u.D.peak:=rfl
   rw [(h0.bootsBasic i).lines ((voteRoot (u := u)) hi hj) (show x∈ u.D.P from mem_range.2
                                                            (Nat.lt_succ_of_le hm.1))]
   exact (Was.travel u.r ..).2 hm

lemma Rope {p:CageQ}(ht:p.Front u) (i x h j a c m:ℕ)
    (he:u.smallQ p.dataN i) (hr:u.smallQ p.visN h)(hs:h≠0)(hi:x∈u.D.P)
    (hv:offer u.s.pave u.x (stem p.visN i h) =rope a j)
    (hA : u.D.W 0+u.D.D p.visN ≤ u.D.W p.visN)
    (hB:u.D.W a+u.D.D p.visN  ≤  u.D.W p.visN)
    (hD:u.D.D a  ≤ 2*u.D.D p.visN)(hc:c∈u.D.P)
    (hh:u.D.swears (post p.dataN p.tagop i 0) x h)
    (ho:u.eye.Pond u.torch.p a j m x c):
    u.eye.Flora u.torch.p p.visN i x (some (h,c)):=by
   let z:=u.eye; let v:=u.torch.p; let L:=stem p.visN i h
   have hQ : z.h0 v p.visN i h=Was.atom 0 ∧ z.f0 v p.visN i h=Was.atom 0
        ∧z.ip v p.visN i h=0 ∧v.shift.f z.D.x L=(1,0) ∧ z.b1 v p.visN i h=true ∧
         z.s1 v p.visN i h=a ∧ z.i1 v p.visN i h=j:=by
      let w:=offer u.s.pave u.x L
      change w.1.1=_∧ w.2.2.1=_∧w.1.2=_∧ w.2.2.2=_∧w.2.1.1=_∧w.2.1.2.1=_∧w.2.1.2.2=_
      have hr : w=rope a j:=hv; simp [hr,rope]
   obtain ⟨hU,hV,hZ,hf,hj,ha,hW⟩:=hQ
   have hp:=ht.point0 h0 i (ht.back0 he)
   have hS(z:ℕ)(hz:z∈u.D.P):u.D.curve (Was.atom 0) 0 true z=some z:=by
       apply h0.basic0 _ (Nat.zero_le _) (Nat.zero_le _)
       have hc : z ≤ u.n:=by exact Nat.le_of_lt_succ (mem_range.1 hz)
       simp [Was.Flight,hc]
   have hY:z.Allow p.visN (Was.atom 0) 0:=by
      refine ⟨(voteRoot (u := u)) (Nat.zero_le _) (Nat.zero_le _),?_⟩
      unfold Was.atom; rw [show cell (hole 0 0)=0 by simp [cell,hole]]
      exact hA
   apply Flora.wet
   apply Pond.born (m:=x) (m':=c) ?_ hj ?_ ?_ (h':=m) ?_
   · have hg: c ≤ z.D.peak:=Nat.le_of_lt_succ (mem_range.1 hc)
     refine ⟨hp,hs,?_,hr,?_,?_,?_,hi,hi,hc,hc,?_,?_,?_⟩
     · change z.D.echo (u.eye.ear _ _ _) _ = _
       rw [show u.eye.ear u.torch.p p.visN i=post p.dataN p.tagop i 0 from ht.ear0 i]
       exact u.D.identity hh
     · rw [hZ]; unfold wideQ; rw [lb_zero]; have hv:=hp.posX; have hs:=hp.lowp.2.1
       nlinarith
     · rw [hZ,hU]; exact hY
     · rw [hV]; exact hY
     · rw [hZ,hU]; exact hS x hi
     · rw [hV]; exact hS c hc
     change min _ ((v.shift.f z.D.x L).1*c+(v.shift.f z.D.x L).2)=_
     rw [hf]; simp [hg]
   · rw [ha]; exact hB
   · rw [ha]; exact hD
   rw [ha,hW]; exact ho
end Chart
end Line
end
end ExactDerandomization.SiteX

end

section

namespace ExactDerandomization.SiteX
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf
noncomputable section

/- Scalar prices determined before unfolding predecessor calls. -/
open MintV
variable {q w h:ℕ}

namespace Line
variable (u:Line (q:=q) (w:=w) (h:=h))

namespace Fabric
variable {u:Line (q:=q) (w:=w) (h:=h)}
variable (v:Fabric u)
namespace Good
variable {v:Fabric u}(e:u.Chart)(hu:v.Good)
include e hu
lemma encs {i:ℕ}(hx:i∈ v.world.S):i< u.n:= mem_range.1 (e.sc.ids _ hu.2.1 hx)
lemma n1 {i:ℕ}(hx:i∈ v.S1):i∈u.D.P:= mem_range.2 ((encs e hu (mem_filter.1 hx).1).trans (by change u.n < u.n+1; omega))
end Good

end Fabric
end Line
end
end ExactDerandomization.SiteX

end

section

namespace ExactDerandomization.SiteX.Line
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At MintV CageQ
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}

namespace Producer
variable (p:Producer)

namespace Quote
variable {p:Producer}{c M o k}(h0:Quote p u c M o k)
include h0
lemma orbit {i x:ℕ}(hi:i < c.m)(hr:x∈u.D.P):
     u.eye.Flora u.torch.p c.visN i x (p.coversF x i) := by
    have ht:= (h0.trace x hr).road i (h0.coil.awake (h0.coil.size0 _ hi))
    unfold coversF; by_cases hz:p.awake x i
    · rw [ite_eq_left hz]; rwa [ite_eq_right hz] at ht
    rw [ite_eq_right hz]; rwa [ite_eq_left (show p.tag x i=0 from by simpa only [Producer.awake,ne_eq,not_not] using hz)] at ht
lemma lacks {x i}(he:x∈u.D.P)(hi:p.awake x i):i < c.m:=lt_of_not_ge fun e=>hi ((h0.trace _ he).maxm i e)
end Quote
end Producer

end
end ExactDerandomization.SiteX.Line

end

section

namespace ExactDerandomization.SiteX
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Plaza _root_.OAI.ExactDerandomization.Sub
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At MintV Line Line.Fabric
noncomputable section

namespace Line
namespace Fabric
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
open Label
variable (v:Fabric u)

lemma weightEnd (a)(ha:¬ Brole a): u.D.W (v.c a 0)=128*(v.m+1)-(64-a)*1:=by
    change Age.W _=_
    unfold c rowL clr; rw [WI]; unfold act weight slackT
    rw [ite_eq_right (show ¬Brole a from ha)]
lemma ageEnd (a)(ha:¬ Brole a):u.D.D (v.c a 0)=1:=by
    unfold c rowL; change Age.D _=_
    rw [Line.rolff,slackT,ite_eq_right ha]
lemma parentL {a b}(hi:¬ Brole a)(he:a<b)(hk:b ≤ 64):
    u.D.W (v.c a 0)+1 ≤ u.D.W (v.c b 0):=by
   have hB:¬Brole b:=by unfold Brole at *; omega
   rw [weightEnd v a hi,v.weightEnd _ hB]
   omega

end Fabric
end Line
end
end ExactDerandomization.SiteX

end

section

namespace ExactDerandomization.SiteX
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Plaza _root_.OAI.ExactDerandomization.Sub
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At MintV Line Line.Fabric Producer
open Fret.Seats Reed
noncomputable section

namespace Studio

lemma arr {i x y q c d l b M n t} (h:l.Mane c b d (postcard (stacc q i) t) (M n) x y) {j:ℕ}(ht:n ≤ j):
     Lot.Mane l c b d (post q n i t) (arrange M j) x y:=by
    have hf: Lot.Mane l c b d (post q n i t) (erode (M n)) x y:=by
        apply Cog.renameR _ h; simp [collapse,post]
    induction j with
    | zero=>have he:n=0:=by omega
            subst n; exact hf
    | succ j ih=>
      by_cases he:n=j+1
      · subst n
        exact .yes (show decide (opt _=j+1)=true by rw [optionX]; simp) hf
      exact .no (show decide (opt _=j+1)=false by rw [optionX]; simp [he]) (ih (by omega))

variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
lemma stationed {p:Cog}{a:ℕ} (_:u.Chart)(he:u.D.active a)(hr:a≠0)
    (hh:∃ _:(uphold a).1≠0, ∀ i,(i=2∨i=4∨i=10∨i=11∨i=15)→(uphold a).1≠i)
    (hx:u.s.scripted (uphold a).1=p):Parcel u a p:=by
   intro v b c0 x y ht hq
   apply (Line.Chart.assigned (u := u)) he ht
   unfold who; rw [ht,ite_eq_right hr]
   obtain ⟨hI,hY⟩:=hh
   unfold codeRank; rw [ite_eq_right hI,ite_eq_right (fun e=>hY _ e rfl),hx]
   exact hq

lemma echoTicket {a x i j c o m:ℕ}{f:ℕ → Cog}(h: u.D.Suite a)
   (hr:o ≤ m)(hs:o ≤ 32)(ht:u.smallQ a i)(hh:2 ≤ c)(he:c ≤ u.v.slope)(hv:rite (stk u a x i) c (f o) j)
   (hz:Parcel u a (arrange f m)):
    u.D.swears (post a o i 0) x j:= by
   intro b hb
   apply h.hired _ 0 (u.Launch h.stage i o 0 ht hs (Nat.zero_le _)) (by omega:1 ≤  c)
             (show c  ≤  u.D.slope from he)
   apply hz _ _ c _ _ (bellU ..)
   exact arr (hv (Dome.glove b x) ⟨_,hb,rfl⟩) hr

lemma scoreTicket {a x i j c o m H:ℕ}{f:ℕ → Cog}(h: u.D.Suite a)(hr:o ≤ m)(hs:o ≤ 32)(ht:u.smallQ a i)
   (hh:2 ≤ c)(he:c ≤ u.v.slope)(hx:H ≤ u.D.high a)
   {V:ℝ}(hp: band (stk u a x i) c H j (f o) V)(hz:Parcel u a (arrange f m)):
    u.D.Voice a x (hole o i) H (j*u.D.D a) V:=by
   obtain ⟨w,hp⟩:=hp
   refine ⟨w,(hp _ (hm (stk u a x i))).1,?_⟩
   intro t hk b he'
   apply h.hired _ t (u.Launch h.stage i o t ht hs (hk.trans hx)) (by omega:1 ≤  c)
             (show c  ≤  u.D.slope from he)
   apply hz _ _ c _ _ (bellU ..)
   exact arr ((hp _ ⟨b,he',rfl⟩).2.digits t hk) hr

lemma positioned {a x}(h:u.D.Suite a)(he:x∈u.D.P)(i j):
   stable (Reed.film (dockA u a x) i j) (Reed.campk (Mold.knob u.r u.v)):=by
   apply spread
   apply Mold.knows u.r u.v u.x u.prog a x (by classical exact of_decide_eq_true h.stage) he
       (show 2  ≤  u.v.slope from h.shape.price)

lemma soonerC {a b H c}(he:u.D.Suite b)(hp:u.D.W a+u.D.D b  ≤ u.D.W b)
    (hh:c ≤  u.v.slope)(hz:H ≤ u.D.high b): H+c*u.D.D b  ≤  u.D.high a:=by
    apply le_trans _ (he.descend hp).2
    exact Nat.add_le_add hz (Nat.mul_le_mul_right _ hh)
end Studio

end
end ExactDerandomization.SiteX

end

section

namespace ExactDerandomization.SiteX.Line.Fabric
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Plaza _root_.OAI.ExactDerandomization.Sub
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At MintV Line Line.Fabric Producer Label
noncomputable section
open scoped Classical

variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
variable (v:Fabric u)(p:Producer)(κ:ℕ)
variable {v p κ}
lemma cap_dual {i t}(h:u.D.Suite v.core12):
    u.D.dual (v.slotWord i) t↔ i<v.Rslots ∧1  ≤ t∧ t ≤ clim u.w0.p := by
   let x:=v.core12
   change decide (paired u.r u.v u.x (hole x i,t))=true ↔_
   have h0:x≠0:=Age.cpos _
   rw [decide_eq_true_eq]; unfold paired
   have hp: (dec x:Crt).1=12:=by simp [x,core12,c,rowL,clr,kit]
   have hz: licensed u.r u.x x:=of_decide_eq_true h.stage
   simp [cell,Scheme.inside,hole,x,hp,h0,hz]

lemma adding (v:Fabric u)(i z)(b:Bool): u.D.pulseQ (v.slotWord i) z b=bell v.core12 (idx b i z) 0:=by
   change (schedule u.r u.v).before b u.D.x (slotWord v i,z)=_
   simp [Scheme.before,schedule,cell,Scheme.inside,hole,location,slotWord,core12]

end
end ExactDerandomization.SiteX.Line.Fabric

end

section

namespace ExactDerandomization.SiteX.Line.Fabric
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Plaza _root_.OAI.ExactDerandomization.Sub
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At MintV Line Line.Fabric Producer Label
noncomputable section
open scoped Classical

variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
variable {v:Fabric u}{p:Producer}{κ:ℕ}

variable (v0:Tags)

lemma vocal (o g i t:ℕ)(f:Site):startsP u.r u.x (bell (v.c o g) i t,f)=true ↔ v.activeR:=by
    unfold startsP; rw [bellU]
    simp only [uphold,c,rowL,clr, Wire.eq,decide_eq_true_eq]
    exact v.workR.symm
lemma rankName (i t o g:ℕ):who (bell (v.c o g) i t)=o:=by
    unfold who; rw [bellU,ite_eq_right (show v.c o g ≠ 0 from Age.cpos _)]
    simp [c,uphold,rowL,clr,kit]

lemma desert12 (i:ℕ)(_:v.Good)(hk:¬v.activeR)(he:u.D.Suite v.core12)(ht:u.Chart)
    (hg:u.s.scripted 12=capprog u.r u.v u.s.pave): u.D.Streams (v.slotWord i) EmptyT:=by
    refine ⟨fun z hz x hx b q hq=>?_,fun _ _ _ _ _ _ hl=>by contradiction,fun _ _ _ _ _ _ _ _ hk _=>by contradiction⟩
    have hl:= Night.pairbill u.r u.v u.x u.prog (v.slotWord i) z hz b
    have hD:u.D.D v.core12=1:=v.ageEnd _ (by decide)
    let C:=u.v.slope
    have hM : 6 ≤  C:=ht.above6
    have hm : u.D.pulseQ (v.slotWord i) z b  ≤  u.D.F.limit:=hl
    rw [v.adding] at hm ⊢
    let w:= (u.D.l.book (bell v.core12 (idx b i z) 0))
    let W:=u.D.W v.core12
    have hv:u.D.l.state C ⟨W,0⟩ (0,glove q x):=by
       refine ⟨ht.e0.shape.account _ hx q hq,?_⟩
       change span C W 0 0 (lb 0+1); rw [lb_zero]; unfold span
       have he:1 ≤ W:=hD ▸ he.well.2; nlinarith [Nat.mul_le_mul_left (C*C) he]
    let Q:=bell v.core12 (idx b i z) 0
    have he0 :Lot.Mane u.D.l C ⟨W,0⟩ (u.D.D v.core12) Q (u.s.scripted 12) (0,glove q x) (0,glove q x):=by
       rw [hg]
       apply Lot.Mane.no
       · have hh : ¬ startsP u.r u.x (Q,(0,glove q x))=true:=mt (v.vocal ..).1 hk
         change startsP u.r u.x (Q,0,glove q x)=false; simpa using hh
       exact .edit rfl hv hv
    have hm1: Lot.Mane u.D.l C ⟨W,0⟩ (u.D.D v.core12) Q u.D.l.P (0,glove q x) (0,glove q x):=by
       apply (Line.Chart.assigned (u := u)) he.stage (bellU ..)
       rw [v.rankName]
       exact he0
    exact he.hired _ 0 hm (by change 1 ≤ C;omega) le_rfl hm1

end
end ExactDerandomization.SiteX.Line.Fabric

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Choice of simultaneous resource and error parameters for the estimator.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Terrain
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon
open SiteX SiteX.Line
open Rain

noncomputable section
open scoped Classical
variable {q w h:ℕ} {r:Rock q w h}

namespace Bank
/- Monetary knobs separated from the syntactic program.
Overspending c for canonical tapes scheduled LAST. Width e is
small label sizing, independent of c. -/

namespace Green
variable {p:MintV} (h0:Green r p)
include h0
lemma boxesK {d i:ℕ}(hp:1 ≤  d)(he:i < r.w.p.K):
   lb i  ≤  p.vol*d:=by
   have hm:=h0.rooms; have hh:=lb_le_inc i; nlinarith
end Green

end Bank
open Bank
namespace Stone
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
variable (v:Fabric u)

lemma zeroR(a i): 1+u.D.D (v.c a i)  ≤  u.D.W (v.c a i):= by
    have he:=(W v a i); have hp:=(D v a i); have hh:=weights v.m a i; have hq:=pace v.m a i
    omega

namespace Rector
variable {v:Fabric u}{p:MintV}(h0:Rector v p)
include h0
lemma endUnits (a:ℕ) (hj:a=14∨a=15∨(a=12 ∧ delta0 (bitR v.t))∨(a=16∧redV (bitR v.t))):
        u.D.Suite (v.c a 0):=by
   apply Fabric.Good.booked h0.chart h0.good
   · rw [Age.Period,ite_eq_right (by unfold Brole; omega)]; omega
   exact ⟨rightR _,Or.inr (by grind)⟩

variable (hc:v.activeR)
lemma frontE : v.leaveE.Front u:=by
   apply h0.provision (by decide) (by decide) (h0.endUnits _ (Or.inl rfl))
                                     (h0.endUnits _ (Or.inr (Or.inl rfl)))
   intro j hj; rw [D]; exact h0.book.saving.boxesK ((pace ..).1) hj
end Rector
end Stone
end
end ExactDerandomization.Terrain

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_QueryCombinators
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed
attribute [-simp] _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Finite query combinators and transparent Bernoulli operations.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Arena
open Counter Relay Rill Glass Fret Mint Swirl Finset Chime Scheme Glass.Rod
open Fret.Seats Chime.Dome

/-! Small combinators on Dome requests. All queries renormalized to
a local "info" origin. External typing covers any wind. -/

namespace Pier
noncomputable section

variable (p:Dome)
variable {u q x y c z t:ℕ}
lemma seal0 (he:p.Suite u)(hi:2  ≤  c):StampX q 0 p u c:= by
   have hs:=he.well.1; unfold StampX Fret.Punct; rw [lb_zero]; change 1+1 ≤ c*p.D u
   nlinarith
lemma seal1 (he:p.Suite u)(hi:2 ≤ c) :StampX q 1 p u c:= by
   have hs:=he.well.1; unfold StampX Fret.Punct; rw [lb_one]; change 1+1  ≤  c*p.D u
   nlinarith
lemma seal_bit (he:p.Suite u)(hi:2 ≤ c) (b:Bool):StampX q (enc b) p u c:=by
   cases b
   · exact seal0 p he hi
   exact seal1 p he hi
lemma seal_mark {H:ℕ}{w:Tape}{V:ℝ}(he:p.Suite u)(hi:Dome.Bullet.roomS ≤ c)
   (hv:Checked w V H){t:ℕ}(hh:t ≤ H): StampX q (enc (dsign w t)) p u c:=by
   have hr:= lb_mono (slate_le _ (safe_d hv hh))
   unfold StampX Fret.Punct; change _+1  ≤ c*p.D u
   unfold Dome.Bullet.roomS at hi; have he1:=he.well.1; nlinarith

section
variable {p:Dome} {u i x y t q z c:ℕ}{f:Kiwi}
  (hu:p.Suite u)(hc:2 ≤ c)(he:Liaison p x u t i)
include hu hc he

lemma shares (b:Bool)(a:Pane)(hp:p.r.proper a)(hs:f.f p.x q=(t,i)):
     ((p.chord u x q).seat (glove a x)).comp 0 c (walk p.s f b true) (0,glove a x)
                                (AtM (p.curve t i b x) a x):= by
   let P:=fun x=> (p.chord u x q).seat (glove a x)
   have hz (x:ℕ)(h:x∈p.P):(P x).OK:=hu.pit h q _ ⟨a,hp,rfl⟩
   have hy := hu.pull_shot he.pays x 0 q (seal0 p hu hc (q:=q)) (by omega:1 ≤ c) ((p.s.loc b).f p.x (t,i))
   refine Lot.Mane.toss (q':=p.pulseQ t i b) (a':=AtM (p.curve t i b x) a x) ?_ rfl
               (plight (p:=P x) (seal0 p hu hc (q:=q)) (hz _ he.xem) (by omega))
               ?_ hy (he.ready.runs i he.holds x he.xem b a hp)
   · change onyx f p.s b p.x (postcard q 0,0)=_
     unfold onyx; simp only [Scheme.token,postcard,dec_round,hs]
   cases hh:p.curve t i b x with
   | none=> exact plight (p:=P x) (seal0 p hu hc (q:=q)) (hz _ he.xem) (by omega)
   | some v=> exact plight (p:=P v) (seal1 p hu hc (q:=q)) (hz _ (he.ready.swaps i he.holds x he.xem b v hh).1) (by omega)

lemma stroll {j n:ℕ}(hr:StampX q n p u c) (b:Bool)(a:Pane)(hp:p.r.proper a)
     (hs:f.f p.x q=(t,i)) (hz:p.curve t i b x=some y):
    ((p.chord u x q).seat (glove a x)).comp j c (walk p.s f b false) (n,glove a x) (n,glove a y):= by
   let P:=fun x=>(p.chord u x q).seat (glove a x)
   have hl(x:ℕ)(h:x∈p.P):(P x).OK:=hu.pit h q _ ⟨a,hp,rfl⟩
   have hy:=he.ready.swaps i he.holds x he.xem b y hz
   refine Lot.Mane.toss (q':=p.pulseQ t i b) (a':=(1,glove a y)) ?_ rfl
          (plight (p:=P x) hr (hl _ he.xem) (by omega)) (plight (p:=P y) hr (hl _ hy.1) (by omega)) ?_ ?_
   · change onyx f p.s b p.x (postcard q j,n)=_
     unfold onyx; simp only [Scheme.token,postcard,dec_round,hs]
   · have hx:=hu.pull_shot he.pays x 0 q hr (by omega: 1 ≤ c) ((p.s.loc b).f p.x (t,i))
     refine ⟨hx.1,le_trans hx.2 ?_⟩; change c*0+c*c*(p.W u-(p.l.book _).w) ≤ c*j+c*c*(p.W u-(p.l.book (p.pulseQ t i b)).w)
     rw [mul_zero,zero_add]; exact Nat.le_add_left _ _
   have hz' := he.ready.runs i he.holds x he.xem b a hp; rw [hz] at hz'; exact hz'

omit hu hc in
lemma street (hz:p.curve t i true x=some y):Liaison p y u t i :=
    ⟨he.pays,(he.ready.swaps i he.holds x he.xem true y hz).1, he.holds,he.ready⟩
end

variable {p:Dome}{u i x y t q z c:ℕ}{f:Kiwi}
  (hu:p.Suite u)(hc:2 ≤ c)(he:Liaison p x u t i)
include hu hc he
lemma cups (hs:f.f p.x q=(t,i))(hz:p.curve t i true x=some y) (g:Cog)
     {H v:ℕ}(hv: StampX q v p u c)(hr:(p.chord u y q).hear H c g 0 v):
    (p.chord u x q).hear H c (escort p.s f g) 0 v:= by
   rintro _ ⟨f,hf,rfl⟩
   exact .seq (stroll hu hc he (seal0 p hu hc) true f hf hs hz) (.seq
              (hr _ ⟨f,hf,rfl⟩) (stroll hu hc (street he hz)
                  hv false f hf hs (he.ready.swaps i he.holds x he.xem true y hz).2))

lemma bowls (hi: Bullet.roomS ≤ c)
     (hs:f.f p.x q=(t,i))(hz:p.curve t i true x=some y) (g:Cog)
     {H v:ℕ}{V:ℝ}(hr:(p.chord u y q).band c H v g V):
    (p.chord u x q).band c H v (escort p.s f g) V:=by
    obtain ⟨w,h⟩:=hr
    have hb:Checked w (V/massB v (p.D u)) H:= (h _ ⟨clearG,p.cleared,rfl⟩).1
    have hp (t:ℕ)(ht:t ≤ H): hear (p.chord u y q) t c g 0 (enc (dsign w t)):= fun x hx=>
                                                 (h _ hx).2.digits t ht
    exact ⟨w,fun a ha=> ⟨hb,⟨fun t ht=> cups hu hc he hs hz g (seal_mark _ hu hi hb ht)
                                                      (hp t ht) _ ha⟩⟩⟩
end
end Pier

/- local switch after a small tag. cost raised simultaneously. -/
namespace Iris
variable {p:Seats}{k m c:ℕ}{v:ℕ → Cog}{C:Cog}

lemma remise (q:Port){c k a t m:ℕ}{v:ℕ → Cog}(h:k ≤ m)
    (hi:q.l.state c ⟨q.w,t⟩ (k,q.src))(he:q.comp t c (v k) (q.s 0) (q.s a)):
    q.comp t c (through v m) (q.s k) (q.s a):=by
    have hf:q.comp t c (.seq Cargo.knock (v k)) (q.s k) (q.s a):=
            .seq (etches _ _ (i:=k) rfl hi he.spots.1) he
    induction m with
    | zero=>have hv:k=0:=by omega
            subst k; exact hf
    | succ i ih=> by_cases hh:k=i+1
                  · subst k; exact .yes (show decide (i+1=i+1)=true by simp) hf
                  exact .no (show decide (k=i+1)=false by simp [hh]) (ih (by omega))

lemma rosary {t y:ℕ}(h:k ≤ m)(hp:p.rite c C k)(he:p.hear t c (v k) 0 y):
        p.hear t c (dial C v m) 0 y:=by
    intro x hx; have hz:=Cargo.expands (p:=p.seat x) (t:=t) (hp x hx)
    exact .seq hz (remise (p.seat x) h hz.spots.2 (he x hx))
lemma parcel {H v0:ℕ}{V:ℝ}(h:k ≤ m)(hp:p.rite c C k)(he:p.band c H v0 (v k) V):
        p.band c H v0 (dial C v m) V:=by
   obtain ⟨w,hq⟩:=he
   have he(t:ℕ)(hr:t ≤ H): p.hear t c (v k) 0 (enc (dsign w t)):= fun x hx=> (hq x hx).2.digits t hr
   exact ⟨w,fun _ hx=> ⟨(hq _ hx).1,⟨fun t ht=> rosary h hp (he t ht) _ hx⟩⟩⟩
end Iris

end ExactDerandomization.Arena

end

section

namespace ExactDerandomization.Arena
open Counter Relay Rill Glass Fret Mint Swirl Finset Chime Scheme Glass.Rod
open Fret.Seats Chime.Dome Pier
noncomputable section
open scoped Classical

namespace Flash

variable (p:Dome) {u c q x:ℕ}
lemma pureQ (hu:p.Suite u)(hx:x∈p.P)(hc:2 ≤ c)
   (m:ℕ)(hp:StampX q m p u c) : (p.chord u x q).rite c (plumb m) m:= by
    exact pointed0 (hu.pit hx q) hc (seal0 p (q:=q) hu hc) hp
lemma picks (hu:p.Suite u)(hx:x∈p.P)(hc:2 ≤ c)(a n:ℕ){g:Cog}
    (hg:(p.chord u x q).rite c g a)(hp:StampX q n p u c) :
    (p.chord u x q).rite c (chose g n) (win a n):=by
    apply Seats.steer hg
    · intro h; unfold win; rw [ite_eq_left h]; exact Seats.blankD (hu.pit hx q) hc
    intro h; unfold win; rw [ite_eq_right h]; exact pureQ p hu hx hc _ hp

/-- one visit interpreted as a boolean at the endpoint, payload already rebased. -/
lemma maskB {h:Harp}{v:Harp.Wick}{b i x q:ℕ}{f:Option (ℕ×ℕ)}{C:Cub ℕ (ℕ×ℕ×NoteM)}
    (hu:v.d.Suite u)(hx:x∈v.d.P)(hc:2 ≤ c)(hh:v.d.W b+v.d.D u ≤ v.d.W u)
    (hz:v.Veil h b){m:NoteM}(hr:C.f v.d.x q=(b,i,m))(he:v.Ok m)
    (hf:v.r.Flora h.p b i x f)(a:Bool)
    (ha:match f with
        | none=>a=false
        | some (_,y) => ∀ p,v.d.r.proper p→ h.lit v.d.x m y p=(a,p)):
   (v.d.chord u x q).rite c (Dome.Bullet.snap (garnish C)) (enc a) :=by
   have hg:(garnish C).f v.d.x q=hole b (enc (i,m)):=by
            change enc ((C.f _ _).1,enc (C.f _ _).2)=_
            rw [hr]; rfl
   apply Bullet.copy v.d hu hc hx hh hg (t:=0) (seal_bit _ hu hc (q:=q) a)
   intro p hp
   have ht:= hz _ _ he _ _ hf p hp
   change v.d.talk _ _ _
   cases f with
   | none=> have hs:a=false:=ha
            subst a; exact ht
   | some g=> obtain ⟨t,y⟩:=g
              dsimp only [Harp.Wick.state] at ha ht
              rw [ha p hp] at ht; exact ht

end Flash

end
end ExactDerandomization.Arena

end

section

namespace ExactDerandomization.Arena
open Counter Relay Rill Glass Fret Mint Swirl Finset Chime Scheme Glass.Rod
open Fret.Seats Chime.Dome Pier Fret.Lyric Reed.Lu
noncomputable section
open scoped Classical

namespace Amber

variable {p:Dome} {a q x y T H n:ℕ} {c d m:ℕ} {k:Knob}
lemma onQ {s:Seats} (r:Knob)(f:Lyric)(v:ℕ)(ht: Standard s r T)
   {x:ℝ}(hp:Chor r c T s f x)(hc:1  ≤  c) (he:H+(tail (reset f v))*s.d  ≤  T)
   (hs:(cost (reset f v) c) ≤ d) (hr:|x|  ≤  massB v s.d) :
   s.band d H v (roost r f v) x:= Seats.flex (sing (ht.ring0 hp _ hr) hc he)
                                       (cost_hi (p:=reset f v) hc) hs le_rfl

lemma steam {s:Seats} (r:Knob)(v:ℕ)(ht:Standard s r H)
   (hs:powder 100 ≤ c): s.band c H v (snow r v) 0:= by
   have hp:Chor r 2 H s (son 0 v) 0:=by simpa only [Nat.cast_zero] using ht.shins 2 v 0 (by simp)
   exact flex (sing hp (by omega) (by simp [son,tail])) (cost_hi (p:=son 0 v) (c:=2) (by omega)) hs le_rfl
end Amber
end
end ExactDerandomization.Arena

end

section

namespace ExactDerandomization.Arena
open Hie Analysis Counter Relay Rill Glass Fret Mint Swirl Finset Chime Scheme Glass.Rod
open Fret.Seats Chime.Dome Pier Fret.Lyric Reed.Lu
noncomputable section
open scoped Classical
namespace Song

variable (a:Cub ℕ Bool) {P:Seats}
lemma park {t c:ℕ} {f g:Cog}{r s:Site}{v:Port}
    (hp:a.f v.l.x v.info=true)(he:v.comp t c f r s):v.comp t c (pleas a f g) r s:=
    Lot.Mane.yes (by change a.f _ ((token (postcard _ _)).1)=_; rw [token,postcard,dec_round]; exact hp) he
lemma parks {t c:ℕ} {f g:Cog}{r s:Site}{v:Port}
    (hp:a.f v.l.x v.info=false)(he:v.comp t c g r s):v.comp t c (pleas a f g) r s:=
    Lot.Mane.no (by change a.f _ ((token (postcard _ _)).1)=_; rw [token,postcard,dec_round]; exact hp) he
lemma pinTrue {i T c:ℕ}{v:ℝ}{f g} (hp:a.f P.l.x P.info=true)(ht:P.band c T i f v):
    P.band c T i (pleas a f g) v:=by
    obtain ⟨w,h⟩:=ht
    exact ⟨w,fun x hx=> ⟨(h _ hx).1,⟨fun t ht=>park a hp ((h _ hx).2.digits t ht)⟩⟩⟩
lemma pinFalse {i T c:ℕ}{v:ℝ}{f g} (hp:a.f P.l.x P.info=false)(ht:P.band c T i g v):
    P.band c T i (pleas a f g) v:=by
    obtain ⟨w,h⟩:=ht
    exact ⟨w,fun x hx=> ⟨(h _ hx).1,⟨fun t ht=>parks a hp ((h _ hx).2.digits t ht)⟩⟩⟩

namespace Paint
variable {k s T c f} {x:ℝ} (h:Standard s k T) (he:Chor k c T s f x)
include h he
lemma divideF (i:ℕ)(hi:1 ≤ i): Chor k c T s (divN f i) (x/(i:ℝ)):=by
    have hz := (h.rove c i).minuet h.sil h.st Doop.flip
    apply Eq.mp _ (h.mult0 he hz)
    rw [show Doop.val .flip _ 0 = (i:ℝ)⁻¹ from ?_,div_eq_mul_inv]
    change (max (i:ℝ) 1)⁻¹=(i:ℝ)⁻¹; rw [max_eq_left]; exact_mod_cast hi
lemma between0 : Chor k c T s (sQ f) (smooth x):=by
    exact h.lo0 (by simpa only [Nat.cast_one]  using h.rove c 1) (h.up0 h.sil he)
lemma quadrat:Chor k c T s (quat f) (x^4):=by
    convert h.mult0 (h.mult0 he he) (h.mult0 he he) using 1 <;> first | rfl | ring
lemma tapS : Chor k c T s (takeF f) (smooth (2*x)^4):=by
    apply quadrat h; apply between0 h
    exact h.mult0 (h.rove c 2) he
lemma went : Chor k c T s (faded f) (fade x):=by
    have hs:Chor k c T s ein 1:= by simpa only [Nat.cast_one]  using h.rove c 1
    apply divideF h _ 2 (by omega)
    exact h.additions (tapS h he) (h.dubs hs (tapS h (h.dubs hs he)))
lemma boosted : Chor k c T s (boostR f) (boost x):=by
    have hs := went h (h.dubs (h.mult0 (h.rove c 4) he) (h.rove c 1))
    convert hs using 1 <;> first | rfl | unfold boost rising; ring_nf
lemma gammed : Chor k c T s (gammaR f) (gamma x):=by
    have hs:=h.dubs (h.rove c 1) (went h (divideF h (h.dubs (h.mult0 (h.rove c 10) he)
                                  (h.rove c 5)) 3 (by omega)))
    convert hs using 1 <;> first | rfl | unfold gamma rising; ring_nf
end Paint
end Song

end
end ExactDerandomization.Arena

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_RowEvaluation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Evaluation of row scores, ranks, and compressed numerical values.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Cambria
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Terrain Terrain.Bank Glass Glass.Rod
open Arena Fret.Seats Pier Arena.Flash Surf Mica BadgeX
noncomputable section
open scoped Classical
variable {q w h:ℕ}

namespace Era

variable {u:Line (q:=q) (w:=w) (h:=h)}
lemma billed (r:Rock q w h): 4≤ tariff r∧Bullet.roomS  ≤ tariff r∧powder 100  ≤  tariff r:=by
    unfold tariff; omega

open Was

end Era
end
end ExactDerandomization.Cambria

end

section

namespace ExactDerandomization.Cambria
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Terrain Terrain.Bank Glass Glass.Rod
open Arena Fret.Seats Pier Arena.Flash Surf Mica BadgeX
open Fret.Lyric Reed.Lu Arena.Song Arena.Amber
noncomputable section
open scoped Classical
variable {q w h:ℕ}

namespace Wear

namespace Paper
lemma oneself (x:Lyric): same x x:=⟨rfl,rfl,fun _=>rfl⟩
lemma use (f g:Cog) (i:ℕ):same (.use i f) (.use i g):=⟨rfl,rfl,fun _=>rfl⟩
namespace same
lemma stronger {x y m n:Lyric}(h:same x y)(e:same m n)(v:Doop)(b:ℕ):same (.duet v x m b) (.duet v y n b):=by
   obtain ⟨_,_,_⟩:=h; obtain ⟨_,_,_⟩:=e
   simp_all [same,Lyric.weight,Lyric.cost,Lyric.tail]
lemma plies {x y m n:Lyric}(h:same x y)(e:same m n)(v:Doop):same (bi v x m) (bi v y n):=by
   unfold bi; rw [h.1,e.1]; exact h.stronger e v _
lemma score0 {x y}(h:same x y):same (Song.sQ x) (Song.sQ y):=
     (oneself _).plies ((oneself _).plies h _) _
lemma txt {x y}(h:same x y):same (takeF x) (takeF y):=
     let e:= ((oneself _).plies h Doop.prod).score0
     (e.plies e _).plies (e.plies e _) _
lemma rosebud {x y}(h:same x y):same (faded x) (faded y):=
    (h.txt.plies ((oneself _).plies ((oneself _).plies h Doop.minus).txt _) _).plies (oneself _) _
lemma red {x y}(h:same x y):same (boostR x) (boostR y):=
     (((oneself _).plies h Doop.prod).plies (oneself _) Doop.minus).rosebud
lemma stow {x y}(h:same x y)(i):same (reset x i) (reset y i):= h.stronger (oneself _) _ _
end same
end Paper
end Wear
end
end ExactDerandomization.Cambria

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_DiagonalEvaluation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Diagonal estimator evaluation, inherited queries, and resource bounds.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Vessel
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line
open Rain
noncomputable section
open scoped Classical

variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
namespace OrbitV
variable (p:OrbitV u)
namespace Counsel
variable {v:OrbitV u}{k:MintV} (h0:Counsel v k)
include h0
lemma unitV : u.D.Suite (v.channel 17 0):=by
   apply h0.hp.rent
   exact ((Line.Chart.courseV (u := u)) v.dye).2 ⟨h0.he.1,(show 0<(1:ℕ) from Nat.one_pos),⟨rightV _,Or.inr rfl⟩,h0.he.2⟩
omit h0 in
lemma costZ (a i):u.D.W (v.channel a i)= Age.weight v.m a i:=u.rolfe ..

end Counsel

end OrbitV
end
end ExactDerandomization.Vessel

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_TerminalEvaluation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Evaluation of terminal estimator requests and their approximation guarantees.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Gyre
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX
open Line Line.Fabric Fret.Seats
open Cambria.Wear.Paper
open Glass Glass.Rod Tiber.Sky
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}

namespace OrbitR
open Term
namespace Prism
variable (e:Prism u)

namespace Ready
variable {e:Prism u}(he:e.Ready)
include he
lemma motto : u.D.Suite e.src := he.season.endUnits _ (Or.inl rfl)
omit he in
lemma crown :u.D.D e.src=1:= e.v.ageEnd _ (by decide)
lemma includes0 : e.origin.Front u:=he.season.frontE
omit he in
lemma price0: Cambria.Era.tariff u.r ≤ fare u.r u.v:=by unfold fare;omega
omit he in
lemma price2:4 ≤ fare u.r u.v∧ clim u.w0.p+2 ≤ fare u.r u.v ∧ u.v.e+20 ≤ fare u.r u.v:=by
    unfold fare Cambria.Era.tariff Cambria.Era.budget bootC
    change _∧clim u.r.w.p+2 ≤_∧_; omega
omit he in
lemma playsC (x j):(Term.spirit.f u.x (e.screen x j).info)=bitR e.s.t:=by
    change Age.styx (Term.header.f _ _)=_
    change ((dec (dec _ :Stool).1:Crt).2.2.1)=_
    change ((dec (dec (enc ((_,_,_):Stool)):Stool).1:Crt).2.2.1)=_
    rw [dec_round];change (Age.styx (dec (enc _)))=_
    rw [dec_round]
omit he in
lemma toneC (x j) :
    Term.ebit.f u.x (e.screen x j).info=e.v.govern∧
    (Term.avail u.r).f u.x (e.screen x j).info=decide e.v.activeR∧
    (Term.fire u.r).f u.x (e.screen x j).info=decide (j<e.origin.m):=by
    let s:=e.screen x j
    have hp: Term.spirit.f u.x s.info=bitR e.s.t:=Ready.playsC (e := e) x j
    refine ⟨?_,?_,?_⟩
    · change decide ((Term.spirit.f u.x s.info).2.1=2∨ (Term.spirit.f u.x s.info).2.1=3)=_
      have hQ:=congrArg (fun a:Scout=> decide (a.2.1=2∨ a.2.1=3)) hp
      apply hQ.trans
      change _= e.s.t.tag.narrow
      unfold bitR
      cases e.s.t.tag
      · rfl
      · rfl
      · next b h=> cases b <;> rfl
      · rfl
    · have hh: Age.MV (Term.header.f u.x s.info)=e.s.m:=by
           change Age.MV (dec (dec (enc ((_,_,_):Stool)):Stool).1)=_
           rw [dec_round];change Age.MV (dec (enc _))=_
           rw [dec_round]
      change decide (operateR u.r.w (Age.MV _) (Term.spirit.f u.x s.info))=_
      rw [hh,hp]
      simp only [decide_eq_decide]
      exact e.v.workR.symm
    change decide (leftQ.f _ _ < _)=_
    rw [show leftQ.f u.x s.info=j by simp [s,leftQ,film,info,panelx]]
omit he in
lemma gem (b a:ℕ)(x j): (Tiber.Sky.seek a b ⟨_,Tiber.Sky.whoK true⟩).f
                                        u.x (e.screen x j).info=hole (e.v.c a 0) (hole b j):=by
    have h: Reed.V u.x (e.screen x j).info=(e.src,j,0):=dec_round ..
    change hole (pointer (Reed.V u.x _).1 _) (hole _ _)=_
    unfold Tiber.Sky.whichSide;rw [h]
    have hs:pointer e.src a=e.v.c a 0:=Stone.pointing ..
    rw [hs]; change hole _ (hole _ (Reed.V u.x (e.screen x j).info).2.1)=_
    rw [h]
omit he in
lemma spinC (i x j): (Term.te i).f u.x (e.screen x j).info=
                       (e.v.slotWord j,i):=by
    have h: Reed.V u.x (e.screen x j).info=(e.src,j,0):=dec_round ..
    have hs:pointer e.src 12=e.v.c 12 0:=Stone.pointing ..
    change (hole (pointer (Reed.V u.x _).1 12) (leftQ.f u.x _),i)=_
    have hb:leftQ.f u.x (e.screen x j).info=j:=by change (Reed.V u.x (e.screen x j).info).2.1=j;rw [h]
    rw [h,hb,hs];rfl
end Ready

end Prism
end OrbitR
end
end ExactDerandomization.Gyre

end

section

namespace ExactDerandomization.Gyre.OrbitR.Prism
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX
open Line Line.Fabric Fret.Seats
open Cambria.Wear.Paper
open Glass Glass.Rod Tiber.Sky Term Producer
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Prism u}{f:Bool→Producer}{tb:ℕ→ℕ→ℕ}
lemma chooses {a:Cub ℕ Bool}{v:Seats}{p f:Cog}{c:ℕ}{i:ℕ}(h:a.f v.l.x v.info=true)
    (he:v.rite c p i):v.rite c (pleas a p f) i :=
    fun _ hx=>Song.park a h (he _ hx)
lemma doesno {a:Cub ℕ Bool}{v:Seats}{p f:Cog}{c:ℕ}{i:ℕ}(h:a.f v.l.x v.info=false)
    (he:v.rite c f i):v.rite c (pleas a p f) i :=
    fun _ hx=>Song.parks a h (he _ hx)
namespace Enabled
variable (he:Enabled e f tb)
include he
lemma capR (h:e.v.govern=true){i:ℕ}(hi:i<e.v.Rslots){t x:ℕ}(ht:0<t)(hs:t ≤ clim u.w0.p)
    (hx:x∈u.D.P):
    Pier.Liaison u.D x e.src (e.v.slotWord i) t ∧
    u.D.curve (e.v.slotWord i) t true x = if tb x i=t then some ((f false).locate x i) else none:=by
    obtain ⟨hd,hp,hv⟩:= (he.allocate h).guide x hx i hi t ht hs
    refine ⟨⟨?_,hx,hd,hp⟩,hv⟩
    rw [show cell (e.v.slotWord i)=e.v.c 12 0 by simp [Fabric.slotWord,hole,cell],(Ready.crown (e := e))]
    exact Fabric.parentL e.v (by decide) (by decide) (by decide)

lemma roves (h:e.s.govern=true){i:ℕ}(hi:i< e.v.Rslots)
    {x:ℕ}(hx:x∈u.D.P)(a:ℕ) (ha:a ≤ clim u.w0.p):
   let c:=rankF u
   (e.screen x i).rite c (rally u.D.s a) (if tb x i ≤ a then tb x i else 0):=by
    intro c
    let S:=e.screen x i
    let b:=tb x i
    let p:= e.v.slotWord i
    have hp:= he.ready
    have hs:=hp.motto
    have hm:4 ≤ c∧ clim u.w0.p+2 ≤ c:=⟨(Ready.price2 (u := u)).1,(Ready.price2 (u := u)).2.1⟩
    have hW:2 ≤ c:=by omega
    induction a with
    | zero=>
      have ht:(if tb x i ≤ 0 then tb x i else 0)=0:=by split<;>omega
      rw [ht]; exact Fret.Seats.blankD (hs.pit hx S.info) hW
    | succ a ih=>
      let d:=a+1
      have hj:=he.capR h hi (show 0<d by unfold d;omega) ha hx
      have hz := (Ready.spinC (e := e)) d x i
      rintro _ ⟨f',hf,rfl⟩
      have hQ := Pier.shares hs hW hj.1 true f' hf hz
      have hc':u.D.s=u.D.s:=rfl
      by_cases hc:b=d
      · rw [ite_eq_left (show tb x i ≤ a+1 from hc.le)]
        rw [hj.2,ite_eq_left hc] at hQ
        let y:= (f false).locate x i; let r:=u.D
        have hF:r.curve p d true x=some y:=hj.2.trans (ite_eq_left hc)
        have hv := (hj.1.ready.swaps d hj.1.holds x hx true y hF)
        have hR:= Pier.stroll hs hW (Pier.street hj.1 hF) (Pier.seal1 r (q:=S.info) hs hW)
                                       (j:=0) false f' hf hz hv.2
        apply Lot.Mane.seq hQ

        refine Lot.Mane.no ?_ (Lot.Mane.seq hR ?_)
        · exact (show decide (1= (0:ℕ))=false from rfl)
        have hL:= hs.pit hx S.info (glove f' x) ⟨f',hf,rfl⟩
        have hl : Punct S.head c (tb x i):=by
             unfold Punct;change lb b+1 ≤ c*u.D.D e.src
             have h1:=lb_le_inc d; have h2:d≤ clim u.w0.p:=ha
             rw [(Ready.crown (e := e)),hc]; omega
        exact etches _ _ (i:=1) hc.symm hR.spots.2 (plight hl hL (by omega))
      rw [hj.2,ite_eq_right hc] at hQ
      have hq:(if tb x i  ≤ d then tb x i else 0)=if tb x i ≤ a then tb x i else 0:=by
                   unfold b d at *; split <;> split <;> omega
      rw [hq]
      exact Lot.Mane.seq hQ (Lot.Mane.yes (show decide (0 =(0:ℕ))=true from rfl)
                                    (ih (by omega) (glove f' x) ⟨_,hf,rfl⟩))

lemma mounted (x:ℕ) (hx:x∈u.D.P)(i:ℕ)(ht:u.smallQ e.src i) :
    let g:= e.lifted (f false) tb
    let c:=rankF u
    (e.screen x i).rite c (Term.ent u.r u.v) (g.tag x i):=by
   intro g c; let s:=e.screen x i
   let t:= clim u.w0.p
   have h0:= he.ready; have hC:= (he.report.secure false)
   have h2:e.v.activeR:=he.onR
   have hp:=h0.motto
   have h3:4 ≤ c ∧t+2 ≤ c∧u.eye.e+20 ≤ c:=(Ready.price2 (u := u))
   have hk:=(Ready.toneC (e := e)) x i
   apply chooses (hk.2.1.trans (decide_eq_true h2))
   by_cases hz:e.v.govern=true
   · have hm:g.tag x i=tb x i:=ite_eq_left hz
     rw [hm]
     apply chooses (hk.1.trans hz)
     by_cases hu:i< e.v.Rslots
     · apply chooses (hk.2.2.trans (decide_eq_true hu))
       have he0:tb x i ≤ t:=by
          by_cases hb:tb x i=0; rw [hb];omega
          exact ((he.allocate hz).bound x i hb).2
       have he1:= he.roves hz hu hx t le_rfl
       change s.rite c _ (if tb x i ≤ t then _ else 0) at he1
       rwa [ite_eq_left he0] at he1
     apply doesno (hk.2.2.trans (decide_eq_false hu))
     have hh:tb x i=0:=by by_contra hp; apply hu (hC.suit.lacks hx ((he.allocate hz).bound x i hp).1)
     rw [hh]; exact Fret.Seats.blankD (hp.pit hx s.info) (by omega)
   apply doesno (hk.1.trans (by cases h:e.v.govern; rfl; contradiction))
   let w:= e.v.terminal false
   have hg:g.tag x i=Flash.win ((f false).tag x i) 1:=by
        unfold g lifted
        dsimp only; rw [ite_eq_right hz]; unfold Flash.win Producer.awake; split <;> simp_all
   rw [hg]; apply Flash.picks u.D hp hx (by omega) _ _ _ (Pier.seal1 _ hp (by omega) (q:=s.info))
   have hv := hC.suit
   have hd:u.D.D w.dataN=1:=e.v.ageEnd _ (by decide)
   have heD:u.D.D w.visN=1:=by rw [← hv.coil.grain]; exact hd
   have hm:u.smallQ w.dataN i:=by
        change lb i ≤ u.eye.e*u.D.D w.dataN;rw [hd,←(Ready.crown (e := e))]; exact ht
   let z:=(f false).tag x i
   have hP : Punct s.head c z:=by
         have hf:= (hv.trace _ hx).fits i hm
         change lb z ≤ u.eye.e*u.D.D w.visN at hf;rw [heD] at hf
         unfold Punct;change lb z+1 ≤ c*u.D.D e.src; rw [(Ready.crown (e := e))];omega
   apply Bullet.copy u.D hp (by omega) hx _ ((Ready.gem (e := e)) 0 9 x i)
                                    hP ((hv.trace _ hx).next i hm)
   rw [(Ready.crown (e := e))];exact e.v.parentL (by decide) (by decide) (by decide)

lemma ancestor {y x:ℕ}(h:e.v.govern=true)(he1 : e.v.finalE x y≠0):
    ∃ i,(f false).awake x i∧ (f false).locate x i=y ∧tb x i≠0:=by
    have hu:= he.report.secure false
    have hv : e.v.aimE false x y ≠0 := by
         intro hk
         apply he1
         unfold Fabric.finalE forecast current; dsimp only
         rw [ite_eq_left (show Net.onQ u.plotM.gap e.v.m (e.v.t.key u.plotM)=true from he.onR)]
         change e.v.grid.pre e.v.grains (e.v.trio false) e.v.t.two x y*_*_=_
         rw [show e.v.grid.pre e.v.grains (e.v.trio false) e.v.t.two x y=0 from ?_];ring
         change e.v.grid.pre e.v.grains (e.v.trio false) false x y=0 at hk
         unfold At.Grid.pre at hk ⊢
         split at hk <;> split <;> grind
    obtain ⟨i,hi,hq⟩:=hu.light.defend x y hv
    refine ⟨i,hi,hq,?_⟩
    apply ((he.allocate h).quota _ _ hi).2
    rw [hq]
    by_contra! h0
    let d:=e.v.grid
    have hk : 1  ≤ d.rankin e.v.grains y:=by
         apply (Analysis.rank_ge (show (0:ℝ)<1 by norm_num)).mpr
         apply lt_of_lt_of_le h0 (card_le_card _)
         intro x hx; obtain ⟨hx,i,hi,hj⟩:=mem_filter.1 hx
         refine mem_filter.2 ⟨(hu.light.insured _ _ hi).1, Eq.ge ?_⟩
         exact hj ▸ he.report.seat x i hi
    apply he1
    unfold Fabric.finalE forecast current; dsimp only; rw [ite_eq_left (show Net.onQ u.plotM.gap e.v.m (e.v.t.key u.plotM)=true from he.onR)]
    have hz :d.incG e.v.grains y=0:=by unfold At.Grid.incG;rw [ite_eq_left (show d.sp=true from h), shutoff_zero (by linarith)]
    change _ * d.incG e.v.grains y * _=0
    rw [hz];ring
end Enabled
end
end ExactDerandomization.Gyre.OrbitR.Prism

end

section

namespace ExactDerandomization.Gyre.Term
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX
open Line Line.Fabric Fret.Seats
open Cambria.Wear.Paper
open Glass Glass.Rod Tiber.Sky
noncomputable section
open scoped Classical
variable {q w h:ℕ}

variable (r:Rock q w h)

variable (v:Tags)(p:MintV)
namespace Budget0
open Cambria.Wear
lemma mantis (r:Rock q w h)(p:MintV)(u v:Tags)(i j:ℕ):Paper.same (H r u p i) (H r v p j):=by
    let a:= tuneE r u i
    let b:= tuneE r v j
    have h0(x):Paper.same (a x) (b x):=by
       induction x with
       | zero=>exact oneself _
       | succ x ih=>exact same.plies ih (Paper.use ..) _
    have h:= h0 r.w.p.T
    have hg : Paper.same (Song.gammaR (a r.w.p.T)) (Song.gammaR (b r.w.p.T)):= by
           apply Paper.same.plies (oneself _)
           apply Paper.same.rosebud
           apply Paper.same.plies _ (Paper.oneself _) Doop.prod
           exact ((oneself _).plies h _).plies (oneself _) _
    apply Paper.same.stow
    exact (((oneself _).plies ((oneself _).plies (Paper.same.red (Paper.use ..)) _) _).plies hg _)
lemma fareE (r:Rock q w h)(v:Tags)(p:MintV)(k:ℕ):
    let h:= H r v p k; let c:=wallet r v
    c  ≤ Budget0.cost r v p∧ h.cost c ≤ Budget0.cost r v p∧h.tail  ≤ Budget0.cost r v p:=by
    intro h c
    have he:= mantis r p v noneT k 0
    change same h _ at he
    obtain ⟨h1,h2,h3⟩:=he
    rw [h2,h3]; unfold Budget0.cost; dsimp only; unfold c; omega

end Budget0
end
end ExactDerandomization.Gyre.Term

end

section

namespace ExactDerandomization.Gyre.OrbitR.Prism
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX
open Line Line.Fabric Fret.Seats
open Cambria.Wear.Paper
open Glass Glass.Rod Tiber.Sky Term Producer
open Helix.Torch
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Prism u}{f:Bool → Producer}{tb:ℕ→ℕ→ℕ}

namespace Court
variable (h0:Court e f tb)
include h0

omit h0 in
lemma skewed(x j): Term.header.f u.x (e.screen x j).info=kit 14 (e.v.m,0) (bitR e.v.t) (enc (Print.issued e.v.dye)):=by
    change (dec (Reed.V _ _).1:Crt)=_
    have hp: Reed.V u.x (e.screen x j).info=(e.src,j,0):=dec_round ..
    rw [hp]; exact Wire.eq _

lemma readyK : 4 ≤ rankF u∧powder 100 ≤ rankF u∧Bullet.roomS ≤ rankF u:= by
    have h:=h0.step0.ready
    have hp:= (Ready.price0 (u := u))
    exact ⟨(Ready.price2 (u := u)).1,le_trans (Cambria.Era.billed ..).2.2 hp,le_trans (Cambria.Era.billed ..).2.1 hp⟩
lemma stake0{x:ℕ}(hx:x∈u.D.P)(j): Lu.Standard (e.screen x j) (b0 u.r u.v) e.Tc:=by
   let W:= Budget0.cost u.r u.v e.p; let p:= e.target x
   have hs:=h0.step0.ready
   have ht:e.Tc ≤ u.D.H := by
        have hk:=Studio.stayedC hs.motto le_rfl h0.stake
        rw [(Ready.crown (e := e)),mul_one] at hk; exact hk
   exact ⟨Studio.positioned hs.motto hx j 0,spanFilm (Studio.vital (u:=u) _ ht) ..⟩
omit h0 in
lemma invoice(x j:ℕ)(a:ℕ)(hb:e.v.govern=true):
    Term.portals u.r u.x (e.screen x j).info=e.heightR ∧
      Term.atlas a u.x (e.screen x j).info=hole (e.stationE a) (hole 1 0) :=by
    let k:=e.screen x j
    have hp:=(Court.skewed (e := e)) x j
    have hh:= (Ready.playsC (e := e)) x j
    refine ⟨?_,?_⟩
    · unfold portals heightR; rw [hh]
      unfold Fabric.govern at hb
      unfold bitR Quest.steps
      cases he:e.s.t.tag <;> rw [he] at hb <;> first|contradiction|skip
      next b i=> cases b <;> rfl
    unfold Term.atlas; rw [hp]
    dsimp only [kit,Age.env,Age.styx,Age.MV]
    rw [dec_round]; rfl

omit h0 in
lemma seeks(x j):need.f u.x (e.screen x j).info=e.v.t.two:=by
    let s:= Term.spirit.f u.x (e.screen x j).info
    change (if decide (s.2.1=4) then false else s.2.2.2)=_
    have hq:s=bitR e.v.t:=Ready.playsC (e := e) x j
    rw [hq]
    unfold bitR Quest.two
    cases h:e.v.t.tag
    · simp [shaped,Kind.paired]
    · simp [shaped,Kind.paired]
    · next b u=> cases b <;> simp [shaped,Kind.paired]
    simp [shaped,Kind.paired]

lemma realm {a}(h:u.D.W a+1 ≤ u.D.W e.src):e.Tc ≤ u.D.high a:=by
    have hs:=h0.step0.ready
    have ht:= Studio.soonerC hs.motto ((Ready.crown (e := e)).symm ▸ h) h0.stake le_rfl
    rw [(Ready.crown (e := e)),mul_one] at ht; exact ht

lemma seesR {x j y:ℕ}(hx:x∈u.D.P)(hi:(f false).awake x j)(hq:(f false).locate x j=y):
    let v:=e.screen x j
    v.rite (rankF u) sees (enc (lampC e y)):=by
   subst y
   let y:=(f false).locate x j
   let s:=e.screen x j; let h:=(h0.step0.report.secure false)
   let v:=e.v.terminal false
   let p0:= enc (Print.issued e.s.dye); let p:=trail e.s.t.t p0
   let hP:NoteM:=Helix.Torch.waxy p
   have hv : Term.noteQ.f u.x s.info=(v.visN,j,hP):=by
         change (pointer (Reed.V u.x _).1 10,(leftQ.f _ _),_)=_
         have hu:= (Court.skewed (e := e)) x j
         have he: Reed.V u.x s.info=(e.src,j,0):=dec_round ..
         rw [show pointer (Reed.V u.x s.info).1 10 = v.visN from ?_,show leftQ.f u.x s.info=j from
                    congrArg (fun x:Stool=>x.2.1) he]
         · let v0:Crt:=Term.header.f u.x s.info
           change (v.visN,j,( (1,0),enc (trail (Age.styx v0).1.2.2.2 (Age.env v0))))=_
           rw [show v0=_ from hu]; rfl
         rw [he]; exact Stone.pointing ..
   have hs:=h0.step0.ready
   have hr:u.wick0.Ok hP:=by
          have hk:= hs.season.good.2.2.2.2.2.1
          refine ⟨Helix.Torch.housed u.r u.v u.x (by decide:(4:ℕ) ≤16) (Nat.zero_le _) ?_ (Nat.zero_le _) (Nat.zero_le _) (Print.boxbound _).le,
                                 NeZero.pos u.n,Nat.zero_le _⟩
          change e.s.t.t≤ roof u.r u.x
          exact le_trans (Nat.le_add_right ..) hk
   have ht :u.D.W v.visN+u.D.D e.src ≤ u.D.W e.src:=by
        rw [(Ready.crown (e := e))];exact Fabric.parentL e.v (by decide) (by decide) (by decide)
   have hk:u.eye.Flora u.torch.p v.visN j x (some ((f false).tag x j,y)):=by
         have hf:=h.suit.orbit (h.suit.lacks hx hi) hx
         unfold Producer.coversF at hf; rw [ite_eq_left hi] at hf; exact hf
   refine Arena.Flash.maskB hs.motto hx (by have:= h0.readyK;omega) ht h0.may hv hr hk _ ?_
   intro z hp
   have hh:y ≤ u.n:=Nat.le_of_lt_succ (mem_range.1 (Fabric.Good.n1 hs.season.chart hs.season.good
                                                            (h.light.insured _ _ hi).2))
   change u.torch.lit u.D.x hP y z = (lampC e y,z)
   rw [show u.torch.lit u.D.x hP y z=_ from Helix.Torch.litwax u.r u.v u.x _ p z y hh]
   unfold Helix.Torch.ray
   dsimp only [p,Helix.Torch.trail]
   simp only [ite_eq_right (by decide: ¬ (4:ℕ)<4), ite_true, if_true,p0,dec_round]; rfl

end Court
end
end ExactDerandomization.Gyre.OrbitR.Prism

end

section

namespace ExactDerandomization.Gyre.OrbitR.Prism.Court
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX
open Line Line.Fabric Fret.Seats
open Cambria.Wear.Paper
open Glass Glass.Rod Tiber.Sky Term Producer
open Helix.Torch
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Prism u}{f:Bool → Producer}{tb:ℕ→ℕ→ℕ}
variable (hp:Court e f tb)
include hp

lemma awakeY {x j:ℕ}(h:(f false).awake x j):
   let y:=(f false).locate x j
   e.v.grid.pre e.v.grains (e.v.trio false) e.v.t.two x y=
         if okY e y then (f false).scoreF (e.v.aimE false) x j else 0 :=by
   intro y; let s:=e.v
   have hv:=hp.step0; have ht:= (hv.report.secure false).light.insured _ _ h
   unfold scoreF; rw [ite_eq_left h]
   have hj : y ∈ (s.world.S).filter (fun _=>True):= mem_filter.2 ⟨(mem_filter.1 ht.2).1,trivial⟩
   have he: e.v.aimE false x y= (s.grains x).val s.S1 s.Rslots (s.trio false) y:=ite_eq_left
                       ⟨ht.1,ht.2,Or.inl (rfl : (false:Bool)=false)⟩
   have hh : lampC e y=true ↔ y∈s.S2:=by
       unfold lampC
       rw [Print.shoots]
       unfold Fabric.S2 Spray.dst1
       simp only [dst,retain,mem_filter]; apply (iff_and_self.mpr ?_)
       exact fun _=>(mem_filter.1 ht.2).1
   unfold okY; cases hC:e.v.t.two
   · simp only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true];rfl
   simp only [ite_true, if_true]; rw [show (f false).locate x j=y from rfl,he]
   by_cases hY:y∈s.S2
   · rw [ite_eq_left (hh.2 hY)]; exact ite_eq_left ⟨ht.1,ht.2,Or.inr hY⟩
   rw [ite_eq_right (mt hh.mp hY)]
   exact ite_eq_right fun h=>hY (h.2.2.resolve_left (by decide))

lemma tinted {x i y:ℕ}(he:(e.lifted (f false) tb).awake x i)(hq:(f false).locate x i=y):
   let q:=e.v
   (e.lifted (f false) tb).scoreF q.finalE x i=
          ((if okY e y then (f false).scoreF (q.aimE false) x i else 0)*
                  q.grid.incG q.grains y)*q.t.tower u.plotM q.roll q.m e.across y :=by
    intro v; unfold scoreF; rw [ite_eq_left he]
    have ht:v.activeR:=hp.step0.onR
    have hm:(f false).awake x i:=by
       change (if v.govern then _ else _) ≠ 0 at he
       split at he
       · next hc=> exact ((hp.step0.allocate hc).bound x i he).1
       split at he
       · assumption
       contradiction
    change v.finalE x ((f false).locate x i)=_
    unfold Fabric.finalE forecast current; dsimp only; rw [ite_eq_left (show Net.onQ u.plotM.gap v.m (v.t.key u.plotM)=true from ht)]
    change e.v.grid.pre e.v.grains (e.v.trio false) e.v.t.two x _ * v.grid.incG _ _ * _ = _
    subst y; rw [hp.awakeY hm];rfl

omit hp in
lemma sharp(k:ℕ) : rankF u ≤ bill e ∧
   (Budget0.H u.r u.v e.p k).cost (rankF u) ≤ bill e ∧
   (Budget0.H u.r u.v e.p k).tail ≤ bill e:=Budget0.fareE ..

lemma frail{x i:ℕ}(h:x∈u.D.P)(hi:(f false).awake x i):
   let s:= e.screen x i
   s.band (rankF u) e.Tc e.p.coin originC ((f false).scoreF (e.v.aimE false) x i):=by
    intro s
    let k:=Enabled.frame e
    have he:= hp.step0; have h0:=he.ready
    have hs := (he.report.secure false).suit
    have hs' :=hs.coil
    have hf:u.D.W k.dataN+1 ≤ u.D.W e.src:=e.v.parentL (by decide) (by decide) (by decide)
    have hj:=(hs.voices x h).ready i (hs'.awake (hs'.size0 i (hs.lacks h hi)))
    have hn:u.D.D k.dataN=u.D.D e.src:=(e.v.ageEnd _ (by decide:¬Brole 9)).trans (Ready.crown (e := e)).symm
    rw [show (e.v.terminal false).dataN=k.dataN from rfl,hn] at hj
    apply Bullet.clef u.D h0.motto hp.readyK.2.2 h (by rw [(Ready.crown (e := e))];exact hf)
                 ((Ready.gem (e := e)) 1 9 x i) (hp.realm hf) hj

lemma summitR {x i:ℕ}(hx:x∈u.D.P)(he:e.v.govern=true)(hz:tb x i≠0):
    let b:=f false; let y:=b.locate x i
    let j:=tb x i; let s:=e.screen x i
    s.band (rankF u) e.Tc 0 (summit u.r u.v j) (outV e.v y):=by
    intro b y j s
    have hv:= hp.step0; have hs:=hv.allocate he
    have hm:=hs.bound x i hz
    have hb:= hv.ready
    have ht:= hv.capR he ((hv.report.secure false).suit.lacks hx hm.1) (Nat.pos_of_ne_zero hz) hm.2 hx
    obtain ⟨hR,hq⟩:=ht
    have hP:= hR.ready
    have hg:u.D.curve (e.v.slotWord i) (tb x i) true x= some y:= hq.trans (ite_eq_left rfl)
    have hf: y∈u.D.P := (hP.swaps _ hR.holds x hx true y hg).1
    have hw:u.D.W (e.v.c 13 0)+1 ≤ u.D.W e.src := e.v.parentL (by decide) (by decide) (by decide)
    have hL: (seek 13 1 ⟨_,Kn.fix 0⟩).f s.l.x s.info=hole (e.v.c 13 0) (hole 1 0):=by
        have h1: Reed.V u.x s.info=(e.src,i,0):=dec_round ..
        change hole (pointer (Reed.V u.x s.info).1 13) (hole 1 0)=_
        rw [h1,show pointer e.src 13=e.v.c 13 0 from Stone.pointing ..]
    apply Pier.bowls hb.motto ((by omega: 2 ≤ 4).trans hp.readyK.1) hR hp.readyK.2.2 ((Ready.spinC (e := e)) j x i) hg
    apply Bullet.clef u.D hb.motto hp.readyK.2.2 hf (by rw [(Ready.crown (e := e))]; exact hw) hL (hp.realm hw)
    simpa only [Nat.zero_mul] using hp.rank0 he y hf

lemma prompter {x i:ℕ}(hx:x∈u.D.P)(he:e.v.govern=true)(hz:tb x i≠0)(k:ℕ):
    let b:=f false; let y:=b.locate x i
    let j:=tb x i; let s:=e.screen x i
    Chor (b0 u.r u.v) (rankF u) e.Tc s (bright u.r u.v j k) (paintE e k y):=by
   intro b y j s; have hr:= hp.step0
   have hm:2 ≤ rankF u:= (by omega: 2 ≤ 4).trans hp.readyK.1
   obtain ⟨hH,hA⟩:= Court.invoice (e := e) x i k he
   have ha:(Term.candle u.r k).f s.l.x s.info=decide (k<e.heightR):=
                congrArg (fun j=> decide (k<j)) hH
   apply Chor.byear
   by_cases hW:k<e.heightR
   · apply Song.pinTrue _ (ha.trans (decide_eq_true hW))
     have hh:=(hr.allocate he).bound x i hz
     let p:=hr.report.secure false
     obtain ⟨ht,hk⟩:=hr.capR he (p.suit.lacks hx hh.1) (Nat.pos_of_ne_zero hz) hh.2 hx
     have hg: u.D.curve (e.v.slotWord i) (tb x i) true x=some y:= hk.trans (ite_eq_left rfl)
     have hy: y∈u.D.P := (ht.ready.swaps _ ht.holds x hx true y hg).1
     apply Pier.bowls hr.ready.motto hm ht hp.readyK.2.2 ((Ready.spinC (e := e)) j x i) hg
     have hpv: u.D.W (e.stationE k)+1 ≤ u.D.W e.src:=by
       let K:=e.v; have he2:0<K.m:=by
               have hm:K.activeR:=hp.step0.onR; unfold Fabric.activeR Net.onQ at hm; by_contra hn; simp [Nat.eq_zero_of_not_pos hn] at hm
       change Age.W _+1 ≤ Age.W _
       unfold stationE vecL; rw [Line.rolfe]; change Age.weight e.vale 17 0+1 ≤ u.D.W (e.v.c 14 0)
       rw [Stone.W]; exact Age.renewal (a:=14) (i:=0) (n:=K.m) (m:=K.m-1) (by change K.m-1+1 ≤ K.m;omega)
     apply Bullet.clef u.D hr.ready.motto hp.readyK.2.2 hy (by rw [(Ready.crown (e := e))];exact hpv) hA (hp.realm hpv)
     simpa only [Nat.zero_mul] using hp.tower0 he k hW y hy
   apply Song.pinFalse _ (ha.trans (decide_eq_false hW))
   unfold paintE; rw [ite_eq_right hW]
   exact Amber.steam _ _ (hp.stake0 hx i) hp.readyK.2.1

end
end ExactDerandomization.Gyre.OrbitR.Prism.Court

end

section

namespace ExactDerandomization.Gyre.OrbitR.Prism.Court
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX
open Line Line.Fabric Fret.Seats
open Cambria.Wear.Paper
open Glass Glass.Rod Tiber.Sky Term Producer
open Helix.Torch
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Prism u}{f:Bool → Producer}{tb:ℕ→ℕ→ℕ}
variable (hp:Court e f tb)
include hp
omit hp in
lemma pg(x:ℕ){v:ℕ→ℝ}:0 ≤ sumR v x:=by induction x with
                                         | zero=>rfl
                                         | succ x ih=>exact le_trans ih (le_max_left ..)
lemma towerQ (he:e.s.govern=true) (x):
    e.v.t.tower u.plotM e.v.roll e.v.m e.across x=gamma (sumR (fun k=>paintE e k x) u.w0.p.T):=by
    have hG:=hp.step0
    let m:= e.heightR
    let H(n):= sumR (fun k=> e.paintE k x) n
    have hh(d):m  ≤ d→ H d=H m :=by
       induction d with
       | zero=> intro h; exact (show m=0 by omega) ▸ rfl
       | succ n ih=>
                      intro hn; by_cases hs:m=n+1; rw [hs]
                      have ht :m ≤ n:=by omega
                      unfold H; rw [sumR,paintE,ite_eq_right (show ¬ n < m by omega)]
                      change max (H n) 0=_
                      rw [ih ht,max_eq_left (show 0  ≤ H m from by exact pg _)]
    unfold Quest.tower
    let v:=e.s.t
    cases he0:v.main
    · simp only [Bool.false_and,Bool.false_eq_true,ite_false, if_false]
      have hz:m=0:=by unfold m heightR; rw [show e.s.t.main=false from he0];rfl
      change 1=gamma (H _)
      rw [hh u.w0.p.T (by omega),hz]; exact (gamma_full (x:=0) (by norm_num)).symm
    have hm:m=v.steps u.plotM:= ite_eq_left he0
    have hT:m ≤ u.w0.p.T:=by
        rw [hm]
        have hs:= hG.ready.season.good.2.2.2.2.2.2
        unfold Quest.steps
        cases h:v.tag <;> first| exact Nat.zero_le _|skip
        next b i=>rw [show _=v.tag from rfl,h] at hs; cases b<;> dsimp only <;> first|exact le_rfl| exact hs.2
    let s:= fun j=> (e.v.roll e.vale).outV (e.euro j)
    have hb(d): d ≤ m→ H d= Maxer s d e.across x:=by
         induction d with
         | zero=>exact fun _=>rfl
         | succ d ih=> intro h;exact congrArg₂ max (ih (by omega))
                                 (show paintE e d x=_ from ite_eq_left (by change d < m; omega))
    rw [ite_eq_left (show (true && e.v.t.tag.narrow) = true from by rw [show e.v.t.tag.narrow=true from he];rfl)]
    rw [show sumR (fun k=>e.paintE k x) u.w0.p.T=_ from hh u.w0.p.T hT,hb m le_rfl,hm]
    rfl

lemma warmV {j x i:ℕ}(hx:x∈u.D.P)(he:e.v.govern=true)(hz:tb x i≠0):
    let b:=f false; let y:=b.locate x i; let s:=e.screen x i
    Chor (b0 u.r u.v) (rankF u) e.Tc s (tuneE u.r u.v (tb x i) j) (sumR (fun k=>paintE e k y) j):=by
   intro b y s
   induction j with
   | zero=> exact (hp.stake0 hx i).sil
   | succ j ih=> exact (hp.stake0 hx i).up0 ih (hp.prompter hx he hz j)

attribute [local irreducible] tuneE
set_option maxHeartbeats 900000 in
lemma earnsR {i x:ℕ}(hx:x∈u.D.P)(he:e.v.govern=true)(hz:tb x i≠0):
   let b:=f false; let y:=b.locate x i; let s:=e.screen x i
   let X:= b.scoreF (e.v.aimE false) x i
   s.band (bill e) (Hx e) e.p.coin (roost (b0 u.r u.v) (double u.r u.v e.p (tb x i)) e.p.coin) (X*showR e y):=by
   intro b y s X
   let k:=b0 u.r u.v
   have hp0:=hp.step0
   have ht:= hp.stake0 hx i
   have h1:= hp0.allocate he
   have hc:= hp.readyK.1
   have he0:=hp0.report.secure false
   let r:=outV e.v y
   have hv:e.v.grid.incG e.v.grains y=shutoff r:=ite_eq_left he
   let A:=sumR (fun k=> e.paintE k y) u.w0.p.T
   have ha:e.v.t.tower u.plotM e.v.roll e.v.m e.across y=gamma A:=hp.towerQ he y
   have hh0 :=hp.frail hx (h1.bound x i hz).1
   have hU :Chor k (rankF u) e.Tc s (double u.r u.v e.p (tb x i)) (X*showR e y):=by
       have hjp := Song.Paint.boosted ht (Chor.byear (hp.summitR hx he hz))
       have hw:= Song.Paint.gammed ht (hp.warmV (j:=u.w0.p.T) hx he hz)
       have hP: Chor k (rankF u) e.Tc s Song.ein 1 :=by simpa using ht.rove (rankF u) 1
       unfold showR; rw [hv,ha,←mul_assoc]
       exact ht.mult0 (ht.mult0 (Chor.byear hh0) (ht.dubs hP hjp)) hw
   have hu:= (Court.sharp (e := e)) (tb x i)
   let h:=Budget0.H u.r u.v e.p (tb x i)
   have he0:e.Hx+h.tail*s.d ≤ e.Tc:=by
       rw [show s.d=1 from (Ready.crown (e := e)),mul_one]; exact Nat.add_le_add_left hu.2.2 _
   have he1: |showR e y| ≤ 1:=by
       have hr:{x y:ℝ}→in01 x→in01 y→|x*y| ≤ 1:=by
            rintro x y ⟨h1,h2⟩ ⟨h3,h4⟩; rw [abs_le]; constructor <;> nlinarith only [h1,h2,h3,h4]
       unfold showR; rw [ha]
       exact hr (e.v.grid.incG_bounds e.v.grains y) (gamma_mem A)
   have hs:|X*showR e y| ≤ massB e.p.coin s.d:=by
       rw [abs_mul]; refine le_trans (mul_le_mul_of_nonneg_left he1 (abs_nonneg _)) ?_
       rw [mul_one]; exact Seats.maxv hh0
   exact Amber.onQ _ _ _ ht hU (show 1  ≤  rankF u by omega) he0 hu.2.1 hs

lemma plain {i x:ℕ}(hx:x∈u.D.P)(hi:(f false).awake x i)(he:e.s.govern=false):
   let y:=(f false).locate x i; let s:=e.screen x i;let X:=(f false).scoreF (e.v.aimE false) x i
   s.band (bill e) (Hx e) e.p.coin originC (X*showR e y):=by
   intro y s X
   have ha:e.v.grid.incG e.v.grains y=1:=ite_eq_right (by rw [show e.v.grid.sp=e.s.govern from rfl,he];decide)
   have hz:e.v.t.tower u.plotM e.v.roll e.v.m e.across y=1:=by
                         unfold Quest.tower; rw [show e.v.t.tag.narrow=false from he]; simp
   unfold showR; rw [ha,hz,mul_one,mul_one]
   apply flex (hp.frail hx hi) (by have :=hp.readyK;omega) ((Court.sharp (e := e)) 0).1; unfold Tc; omega
lemma salmon (x:ℕ)(hx:x∈u.D.P)(i:ℕ):
     (e.screen x i).band (bill e) (Hx e) e.p.coin (snow (b0 u.r u.v) e.p.coin) 0:=by
   apply flex (steam _ _ (hp.stake0 hx i) hp.readyK.2.1) (by have:=hp.readyK;omega)
              ((Court.sharp (e := e)) 0).1
   unfold Tc; omega

lemma choirR(x:ℕ)(hx:x∈u.D.P)(i:ℕ)(hk:u.smallQ e.src i):
    let g:=e.lifted (f false) tb
    (e.screen x i).band (bill e) (Hx e) e.p.coin
                                 (costamp u.r u.v e.p) (g.scoreF e.v.finalE x i):=by
    intro g; let s:=e.screen x i
    let r:=g.tag x i
    have he:=hp.step0; have hs:= he.ready
    have hm:= he.mounted x hx i hk
    have hw:= higher hm (by have hp:=hp.readyK;omega) ((Court.sharp (e := e)) r).1
    let X:=g.scoreF e.v.finalE x i
    let f0:=f false
    have hc : ebit.f s.l.x s.info=e.v.govern:= ((Ready.toneC (e := e)) x i).1
    have hr : r=(if e.v.govern then tb x i else if f0.awake x i then 1 else 0):=rfl
    have hR:r ≤ clim u.w0.p+1:=by
        rw [hr]; split
        · next ht=>
                   by_cases h:tb x i=0; rw [h]; omega
                   exact ((he.allocate ht).bound x i h).2.trans (by omega)
        split <;> omega
    apply Iris.parcel hR hw
    unfold Term.melody; dsimp only
    by_cases hz:r=0
    · rw [ite_eq_left hz]; unfold Producer.scoreF; rw [ite_eq_right (not_not_intro hz)]
      exact hp.salmon x hx i
    rw [ite_eq_right hz]
    let q:= f0.scoreF (e.v.aimE false) x i; let y:=f0.locate x i
    have hh:f0.awake x i:=by
         rw [hr] at hz; split at hz
         · next hc=> exact ((he.allocate hc).bound x i hz).1
         split at hz; assumption; contradiction
    let Q:=Song.pleas Term.ebit (roost (b0 u.r u.v) (double u.r u.v e.p r) e.p.coin) originC
    have hN: s.band (bill e) e.Hx e.p.coin Q (q*showR e y):=by
       cases hV:e.v.govern
       · exact Song.pinFalse ebit (hc.trans hV) (hp.plain hx hh hV)
       · have hW:r=tb x i:=hr.trans (ite_eq_left hV)
         apply Song.pinTrue _ (hc.trans hV)
         rw [hW]; exact hp.earnsR hx hV (hW ▸hz)
    let a:=lampC e y
    have hY: need.f s.l.x s.info=e.v.t.two:=Court.seeks (e := e) x i
    rw [show g.scoreF _ x i = _ from hp.tinted hz rfl]
    cases ht:e.v.t.two
    · apply Song.pinFalse need (hY.trans ht)
      have hb:okY e y=true:=ite_eq_right (by rw [ht];decide)
      rw [ite_eq_left hb,mul_assoc];exact hN
    apply Song.pinTrue need (hY.trans ht)
    have hO:okY e y=a:=ite_eq_left ht
    have hk:= hp.seesR hx hh rfl
    apply Seats.avis (higher hk (by have :=hp.readyK;omega) ((Court.sharp (e := e)) r).1)
    · intro hj; have hv:a=false:=by
            change enc a=0 at hj; cases ht:a; rfl; rw [ht] at hj; change 1=0 at hj; contradiction
      rw [ite_eq_right (by rw [hO,hv];decide),zero_mul,zero_mul];exact hp.salmon x hx i
    intro hj; have hv:a=true:=by
       change enc a≠0 at hj
       cases he:a
       · rw [he] at hj; exact False.elim (hj rfl)
       rfl
    rw [ite_eq_left (hO.trans hv),mul_assoc];exact hN
end
end ExactDerandomization.Gyre.OrbitR.Prism.Court

end

section

namespace ExactDerandomization.Gyre.OrbitR.Prism
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX
open Line Line.Fabric Fret.Seats
open Cambria.Wear.Paper
open Glass Glass.Rod Tiber.Sky Term Producer
open Helix.Torch
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Prism u}{f:Bool → Producer}{tb:ℕ→ℕ→ℕ}

namespace Ace
variable (hA:e.Ace)
include hA
omit hA in
lemma price : rankF u ≤ Court.bill e∧4 ≤ rankF u∧powder 100 ≤ rankF u:=
    ⟨(Budget0.fareE u.r u.v e.p 0).1,(Ready.price2 (u := u)).1,
       le_trans (Cambria.Era.billed _).2.2 (Ready.price0 (u := u))⟩
lemma emits {x i}(hp:u.smallQ e.src i){h:ℕ}(hv:(e.screen x i).rite (rankF u) (ent u.r u.v) h):
   u.D.swears (post e.src 0 i 0) x h:=
    Studio.echoTicket hA.he.motto (by omega:(0:ℕ) ≤ 1) (by omega) hp (by have :=(Ace.price (e := e));omega)
        (le_trans (Ace.price (e := e)).1 hA.hC) hv hA.hd
lemma songT {x i}(hv:u.smallQ e.src i){X:ℝ}
   (hp:(e.screen x i).band (Court.bill e) e.Hx e.p.coin (Term.costamp u.r u.v e.p) X):
   u.D.Voice e.src x (hole 1 i) e.Hx (e.p.coin*u.D.D e.src) X:=
     Studio.scoreTicket hA.he.motto (show (1:ℕ) ≤ 1 from by omega) (by omega) hv (by have :=(Ace.price (e := e));omega)
                              hA.hC le_rfl hp hA.hd
lemma kingdom {i:ℕ}(h:i ≤ clim u.w0.p+1): u.smallQ e.origin.visN i:=by
    have ht:=lb_le_inc i; have hf:=hA.he.season.book.cost0
    change lb i ≤ u.eye.e*u.D.D _
    rw [show u.D.D e.origin.visN=1 from hA.he.includes0.grain ▸ (Ready.crown (e := e)),mul_one]
    apply ht.trans
    apply le_trans _ hf
    unfold Bank.hx Bank.hu Bank.hi bootC; change i ≤ clim u.r.w.p+1 at h;omega
lemma deadgate (x i:ℕ)(hx:x∈u.D.P)(hi:u.smallQ e.src i)(ht:u.D.swears (post e.src 0 i 0) x 0):
     u.eye.Flora u.torch.p e.origin.visN i x none:=by
    have hf:=hA.he.includes0
    refine Cone.ConeX.Flora.abs ⟨hf.point0 hA.he.season.chart i (hf.back0 hi),hx,?_⟩
    rw [show u.eye.ear u.torch.p _ _ = post e.src 0 i 0 from hf.ear0 i]
    exact u.D.identity ht
end Ace

namespace Court
variable (hp:Court e f tb)
include hp

lemma matter : (tribe e f tb).Light e.v.finalE e.v.S0 e.v.S1:=by
    let g:=tribe e f tb; have hr:=hp.step0; let h:=f false
    have ht:= (hr.report.secure false).light
    have he(k j:ℕ)(hh:g.awake k j):h.awake k j:=by
           change (if _ then _ else _)≠0 at hh
           change (if e.v.govern then tb k j else _)≠0 at hh
           split at hh
           · next hi=> exact ((hr.allocate hi).bound k j hh).1
           split at hh; assumption;contradiction
    refine ⟨fun i j hh=> ht.insured _ _ (he _ _ hh),fun x i j hm hn hQ=> ht.fair _ _ _ (he _ _ hm) (he _ _ hn) hQ,?_⟩
    intro x y ho
    cases hG:e.v.govern
    · have hu: e.v.aimE false x y≠0 := by
          intro hn
          apply ho
          unfold finalE forecast current; dsimp only
          rw [ite_eq_left (show Net.onQ u.plotM.gap e.v.m (e.v.t.key u.plotM)=true from hr.onR)]
          change e.v.grid.pre e.v.grains (e.v.trio false) e.v.t.two x y * e.v.grid.incG e.v.grains y * _=0
          have he: e.v.grid.pre e.v.grains (e.v.trio false) e.v.t.two x y=0:=by
                change e.v.grid.pre e.v.grains (e.v.trio false) false x y=0 at hn
                unfold At.Grid.pre at *; grind
          rw [he];ring
      obtain ⟨i,hi,hx⟩:=ht.defend x y hu
      refine ⟨i,?_,hx⟩
      show (if e.v.govern then _ else if h.awake x i then 1 else 0)≠0
      rw [hG,ite_eq_left hi]; exact Nat.ne_of_gt Nat.one_pos
    obtain ⟨i,ha,hb,hC⟩:= hr.ancestor hG ho
    exact ⟨i,(show (if e.v.govern then _ else _)≠0 from (by rw [ite_eq_left hG];exact hC)),hb⟩
lemma roy {x i:ℕ}: let g:=tribe e f tb
   g.tag x i ≤ clim u.w0.p +1 ∧ (g.awake x i→(f false).awake x i):=by
    intro g; have hr:= hp.step0
    unfold Producer.awake g tribe lifted; dsimp only
    split
    · next he=>
      have hf:= (hr.allocate he).bound x i
      by_cases hh:tb x i=0; simp [hh]
      exact ⟨(hf hh).2.trans (Nat.le_add_right ..),fun _=>(hf hh).1⟩
    split <;> grind
set_option maxHeartbeats 700000 in
lemma plants(hA:e.Ace): e.v.Efine e.p (tribe e f tb):=by
   let g:=tribe e f tb
   have hp0:=hp.step0;have hs:=hp0.ready; have hc:= hs.season; let f0:= f false
   have ht:=hp0.report.secure false
   let N:= e.origin
   refine ⟨⟨hp.matter, hs.includes0,?_,?_⟩,?_,?_,?_⟩
   · intro x hx
     have he(i:ℕ)(hi:u.smallQ e.src i): u.D.swears (post e.src 0 i 0) x (g.tag x i):=
                         hA.emits hi (hp0.mounted x hx _ hi)
     refine ⟨fun i hh=> he _ hh,fun i _=>hA.kingdom hp.roy.1,fun i hA=>?_,fun i hB=>?_⟩
     · by_contra hk
       have hv:= ht.suit.lacks hx (hp.roy.2 (show g.awake x i from hk))
       exact not_lt_of_ge hA hv
     change u.eye.Flora u.torch.p e.origin.visN i x (if g.tag x i=0 then _ else _)
     by_cases hf:g.tag x i=0
     · have he0:= he i hB
       rw [hf] at he0; rw [ite_eq_left hf]; exact hA.deadgate x i hx hB he0
     rw [ite_eq_right hf]
     let p:=e.v.terminal false; let F:=p.visN; let y:=g.locate x i
     have hg:f0.awake x i:= hp.roy.2 (show g.awake x i from hf)
     have hl:= ht.suit.coil
     apply hs.season.chart.Rope hs.includes0 i x (g.tag x i) i F y (f0.tag x i) hB (hA.kingdom hp.roy.1) hf
                  hx _ _ _ _ (Fabric.Good.n1 hc.chart hc.good (ht.light.insured x i hg).2)
                  (he _ hB) ((ht.suit.trace x hx).caseM i hg (hl.awake (hl.size0 i (ht.suit.lacks hx hg))))
     · unfold Mold.offer; dsimp only
       rw [Stone.roleR,ite_eq_right (by decide:(15:ℕ)≠ 2),ite_eq_right (by decide:(15:ℕ)≠4),ite_eq_left rfl]
       exact congrArg (fun v=>rope v i) (Stone.pointing ..)
     · exact Stone.zeroR ..
     · rw [show u.D.D e.origin.visN=1 from e.v.ageEnd _ (by decide)]
       exact e.v.parentL (by decide) (by decide) (by decide)
     rw [show u.D.D e.origin.visN=1 from e.v.ageEnd _ (by decide),show u.D.D F=1 from e.v.ageEnd _ (by decide)];omega
   · intro x hx; exact ⟨fun i hi=>hA.songT hi (hp.choirR x hx i hi)⟩
   · cases hV:e.v.govern
     · exact Or.inr rfl
     exact Or.inl (hp0.allocate hV).t1
   · intro he x i hi
     have hu:g.tag x i=tb x i:=ite_eq_left he
     exact hu.symm ▸ ((hp0.allocate he).bound x i (fun h=>hi (hu.trans h))).2
   intro h i hi t he hr
   have hv:= hp0.allocate h
   have hc:=hv.guide
   have hm : 0∈u.D.P:=mem_range.2 (Nat.zero_lt_succ ..)
   refine ⟨(hc 0 hm i hi t he hr).1,(hc 0 hm i hi t he hr).2.1,fun x hx=>?_⟩
   have hw:= (hc x hx i hi t he hr).2.2
   rw [hw]
   change _=(if g.tag x i=t then _ else _)
   rw [show g.tag x i=tb x i from ite_eq_left h]; rfl
end Court

end
end ExactDerandomization.Gyre.OrbitR.Prism

end

section

namespace ExactDerandomization.Gyre.OrbitR.Prism
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX
open Line Line.Fabric Fret.Seats
open Cambria.Wear.Paper
open Glass Glass.Rod Tiber.Sky Term Producer
open Helix.Torch
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Prism u}

namespace Ace
variable (hb:e.Ace)(hc:¬e.v.activeR)
include hb hc
omit hb in
lemma past : e.v.finalE=fun _ _=>0:=by
    unfold finalE forecast current; dsimp only
    rw [ite_eq_right (show ¬ (Net.onQ u.plotM.gap e.v.m (e.v.t.key u.plotM))=true from hc)]
lemma mark0(x i:ℕ)(hx:x∈u.D.P): (e.screen x i).rite (rankF u) (ent u.r u.v) 0:=by
    let v:= e.screen x i
    have ht: (avail u.r).f v.l.x v.info=false:= ((Ready.toneC (e := e)) x i).2.1.trans (decide_eq_false hc)
    exact doesno ht (blankD (hb.he.motto.pit hx _) (by have :=(Ace.price (e := e));omega))
lemma seed0(x i:ℕ)(hx:x∈u.D.P)(_:u.smallQ e.src i):
   (e.screen x i).band (Court.bill e) e.Hx e.p.coin (Term.costamp u.r u.v e.p) 0:=by
   have hs:=hb.he.motto
   have ht:=(Ace.price (e := e))
   have hm := higher (hb.mark0 hc x i hx) (by omega) ht.1
   have hd:e.Hx≤u.D.H:=by unfold Hx high;omega
   have hp: Standard (e.screen x i) (b0 u.r u.v) e.Hx:=⟨Studio.positioned hs hx i 0,
                          spanFilm (Studio.vital (u:=u) _ hd) ..⟩
   apply Iris.parcel (Nat.zero_le _) hm
   unfold melody; dsimp only; rw [ite_eq_left rfl]
   exact steam _ _ hp (le_trans ht.2.2 ht.1)
omit hb hc in
lemma deltaP (e:Prism u)(hp:e.v.govern=true): Foil.delta0 (bitR e.v.t):=by
    unfold delta0 bitR
    unfold govern at hp
    cases h:e.v.t.tag <;> rw [h] at hp <;> first| contradiction| skip
    next b i=> cases b <;> simp [shaped]
lemma water (hd:u.s.scripted 12=Line.Fabric.capprog u.r u.v u.s.pave):e.v.Efine e.p flat:=by
    let f:=e.origin
    have hx:=hb.he;have he:=hx.season
    have hp(h:e.v.govern=true):= he.endUnits 12 (Or.inr (Or.inr (Or.inl ⟨rfl,Ace.deltaP e h⟩)))
    constructor
    · refine ⟨?_,hx.includes0,fun x hm=>?_,fun x hm=>?_⟩
      · exact ⟨fun _ _ h=> (h rfl).elim,fun _ _ _ h _ _=> (h rfl).elim,
                       fun x y h=>(h ((Ace.past (e := e)) hc ▸ rfl)).elim⟩
      · have he0(i)(hz:u.smallQ e.src i):= hb.emits hz (hb.mark0 hc x i hm)
        exact ⟨he0,fun i h=>hb.kingdom (show 0 ≤ _ from Nat.zero_le _),fun _ _=>rfl,fun i hi=>by
            have hs:=hb.deadgate x i hm hi (he0 i hi)
            exact hs⟩
      exact ⟨fun i hi=>by
         have hr :flat.scoreF e.v.finalE x i=0:=ite_eq_right (fun h=>h rfl)
         rw [hr]
         exact hb.songT hi (hb.seed0 hc x i hm hi)⟩
    · cases h:e.v.govern; exact Or.inr rfl
      exact Or.inl (hp h).stage
    · intro h x i hd; exact (hd rfl).elim
    intro h i hi t ht hj
    have hl :=hp h
    have he0:u.D.dual (e.v.slotWord i) t:= (Line.Fabric.cap_dual hl).2
                                                         ⟨hi,Nat.one_le_iff_ne_zero.2 (by omega),hj⟩
    have hq:= Line.Fabric.desert12 (v:=e.v) i he.good hc hl he.chart hd
    exact ⟨he0,hq.canonicalS,fun x h=>by rw [hq.lines he0 h];exact (ite_eq_right (Nat.ne_of_lt ht)).symm⟩

end Ace
end
end ExactDerandomization.Gyre.OrbitR.Prism

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_UniformEstimator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Simultaneous correctness of one uniform estimator program on all inputs.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Umbra
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring
open Vessel Gamut
noncomputable section
open scoped Classical
variable {q w h:ℕ}

variable {u:Line (q:=q) (w:=w) (h:=h)}

namespace TrustQ
variable {p:MintV}{k:ℕ}(he:TrustQ u p k)
include he
lemma owns(v:Fabric u)(hp:v.Good):Stone.Rector v p:=⟨he.plan.t0,he.chart,hp⟩
lemma ownsV(v:OrbitV u)(hp:v.estate):v.Counsel p:=⟨he.chart,hp,he.plan.t0⟩

lemma scripted(i):u.s.scripted i=Codex.produce p u.r u.v i:=by rw [he.page]
lemma stock:u.s.pave=Codex.atlas u.r:=by rw [he.page]
lemma capdraw:u.s.scripted 12=Line.Fabric.capprog u.r u.v u.s.pave:=by rw [he.scripted,he.stock]; rfl

lemma pearls {a i:ℕ}(hp:u.D.active a)(hm:a≠0)(hk:(uphold a).1=i)
      (hz:i≠0)(he1:∀ k,k=2∨k=4∨k=10∨k=11∨k=15→i≠k):
   Studio.Parcel u a (Codex.produce p u.r u.v i):= by
     have hx:=he.chart
     apply Studio.stationed
     all_goals first|exact hp|exact hx|exact hm|skip
     · rw [hk]; exact ⟨hz,he1⟩
     rw [hk]; exact he.scripted i

lemma pearlR (v: Fabric u)(i j:ℕ)(h:u.D.active (v.c i j))(hz:i≠0)(he1:∀ k,k=2∨k=4∨k=10∨k=11∨k=15→i≠k):
   Studio.Parcel u (v.c i j) (Codex.produce p u.r u.v i):=
      he.pearls h (Age.cpos _) (Stone.roleR ..) hz he1
end TrustQ

end
end ExactDerandomization.Umbra

end

section

namespace ExactDerandomization.Umbra
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Vessel Gamut
noncomputable section
open scoped Classical
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}

namespace Elect
variable (p:MintV) (v:Fabric u)

lemma glacial (v:Fabric u): delta0 (bitR v.t) ↔ v.govern=true:=by
    unfold Line.Fabric.govern bitR delta0
    cases v.t.tag
    all_goals simp [shaped,Kind.narrow]
    all_goals split <;> simp_all

namespace Promised
variable {p:MintV}{i:ℕ}(hg:Promised u p i)
include hg
lemma sooner {b}(hi:u.D.active b)(hp:u.D.W b+u.D.D i ≤ u.D.W i)(he:u.D.Suite i):FullV u p b:=
   hg b hi (by have := he.well.1; omega)
end Promised
end Elect

end
end ExactDerandomization.Umbra

end

section

namespace ExactDerandomization.Umbra
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Vessel Gamut
noncomputable section
open scoped Classical
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
open Elect
namespace TrustQ
variable {p:MintV}{k:ℕ}(hr:TrustQ u p k)
include hr

omit hr in
lemma promiseE {v:Fabric u}{i j:ℕ}(h:Promised u p (v.c j 0))(hi:5 < i)(he:i<j)(hp:j ≤ 64)
    (h1:u.D.active (v.c i 0)):
    FullV u p (v.c i 0):= h (v.c i 0) h1 (v.parentL (by unfold Brole;omega) he hp)
lemma earlierT (v:Fabric u)(j:ℕ)(h:Promised u p (v.c j 0))(he: v.Good)(hu :v.activeR)
    (hj:9<j)(hk:j ≤ 64):∃ f,v.Tgood p f :=
       (TrustQ.promiseE h (show 5<(9:ℕ) by omega) hj hk
                 ((hr.owns v he).midUnits hu 9 0 (Or.inr ⟨rfl,Or.inl (by omega)⟩)).stage).old.T0 v he hu rfl

lemma crownC (v:Fabric u)(he:v.Good)(hp:v.govern=true): u.D.Suite (v.c 12 0):=
       (hr.owns v he).endUnits _ (Or.inr (Or.inr (Or.inl ⟨rfl,(glacial v).2 hp⟩)))

open Gyre Gyre.OrbitR
lemma upK (v:Fabric u)(he:v.Good): (pr p v).Ace:=by
       have hm:= (hr.owns v he)
       have hq:=hr.plan.funds.h8
       have hp:= (Gyre.Term.Budget0.fareE u.r u.v p 0).1
       refine ⟨⟨hm,hp.trans hq⟩,hq,?_⟩
       exact hr.pearlR v 14 0 (hm.endUnits 14 (Or.inl rfl)).stage (by omega) (by intro i;omega)
lemma sovereign(v:Fabric u)(he:v.Good) (hu:v.activeR)(h:Promised u p (v.c 14 0)):
     ∃ f tb,(pr p v).Enabled f tb:=by
       have hh:=hr.upK v he
       cases hp:v.govern
       · obtain ⟨f,hf⟩:=hr.earlierT v 14 h he hu (by omega) (by omega)
         refine ⟨f,fun _ _=>0,hh.he,hu,hf,fun ht=>?_⟩
         change v.govern=true at ht; simp [hp] at ht
       obtain ⟨f,g,h1,h2⟩:= ((TrustQ.promiseE h (show 5<(12:ℕ) by omega) (by omega) (by omega)
                                        (hr.crownC v he hp).stage).old.ψ v he hu hp rfl)
       exact ⟨f,g,hh.he,hu,h1,fun _=>h2⟩
open Gyre.OrbitR.Prism

omit hr in
lemma hstep(v:Fabric u)(h:v.t.ready u.plotM v.m) :
   v.t.steps u.plotM ≤ u.w0.p.T:=by
     have hm:=h.2.2.2.2.2
     unfold Quest.steps
     cases hq : v.t.tag <;> rw [hq] at hm <;> first|exact Nat.zero_le _| skip
     next b i=>
       have hp:i< u.w0.p.T:=hm.2
       cases b <;> first | exact le_rfl | exact hp
lemma umbrella (v:Fabric u)(he:v.Good)(hu:v.activeR)(h:Promised u p (v.c 14 0))
       (j:ℕ) (hh:j<heightR (pr p v)) :
       let e:=pr p v
       ∀ y∈u.D.P, u.D.Voice (e.stationE j) y (hole 1 0) (u.D.high (e.stationE j)) 0 (e.paintE j y):=by
       intro e y hy
       have hm:0<v.m:=by
          have hq:=hu; unfold Fabric.activeR Net.onQ at hq
          by_contra hn; simp [Nat.eq_zero_of_not_pos hn] at hq
       let f:OrbitV u:=⟨e.vale,e.euro j,e.across⟩
       have hx:f.m+1=v.m:=by change v.m-1+1=_; omega
       have hz:e.heightR≤v.t.steps u.plotM:=by
           unfold heightR;split;exact le_rfl;exact Nat.zero_le _
       have hT:j<u.w0.p.T:= lt_of_lt_of_le hh (hz.trans (TrustQ.hstep v he.2))
       have hF:f.estate:=by
          have hL:=he.1;obtain ⟨h1,h2,h3,h4,h5,h6⟩:=he.2
          exact ⟨by omega,h1,le_rfl,by change v.t.i+f.m≤u.plotM.roof;omega,rfl,hT⟩
       have hJ:=hr.ownsV f hF
       have ht:= (hr.owns v he).endUnits _ (Or.inl (show (14:ℕ)=14 from rfl))
       have hk:u.D.W (f.channel 17 0)+u.D.D (v.c 14 0) ≤ u.D.W (v.c 14 0):=by
          rw [Vessel.OrbitV.Counsel.costZ,Stone.D,Stone.W]; exact Age.renewal hx.le
       have hv := (h.sooner hJ.unitV.stage hk ht).old.ε f hF rfl
       rw [paintE,ite_eq_left (show j<e.heightR from hh)]
       have hh:e.s.roll e.vale= forecast u.plotM e.vale:=vault _ _ (show e.vale<e.s.m from by change f.m<v.m; omega)
       rw [hh]; exact hv y hy

lemma terrarium_oai (v:Fabric u)(he:v.Good)(h:Promised u p (v.c 14 0)):
    ∃ f,v.Efine p f:=by
       let e:=pr p v
       have hx:= hr.upK v he
       have ht:=hx.he.season
       by_cases hu:v.activeR
       · obtain ⟨f,g,hf⟩:=hr.sovereign v he hu h
         have hh : Court e f g:=by
             refine ⟨hf,hx.hC,?_ ,?_ ,fun _ j hj=>hr.umbrella v he hu h j hj⟩
             · apply (TrustQ.promiseE h (show 5<(10:ℕ) by omega) (by omega) (by omega)
                            (ht.midUnits hu _ _ (Or.inr ⟨rfl,Or.inl (by omega)⟩)).stage).wick
             intro hk
             have ha:= (ht.midUnits hu 13 0 (Or.inr ⟨rfl,Or.inr ⟨rfl,(glacial v).2 hk⟩⟩))
             exact ((TrustQ.promiseE h (show 5<(13:ℕ) by omega) (by omega) (by omega) ha.stage).old.ω v he hu hk rfl)
         exact ⟨_,hh.plants hx⟩
       exact ⟨_,hx.water hu hr.capdraw⟩

end TrustQ
end
end ExactDerandomization.Umbra

end

end OAI
end

theorem solution : type_of% @OAI.ExactDerandomization.Umbra.TrustQ.terrarium_oai := @OAI.ExactDerandomization.Umbra.TrustQ.terrarium_oai
