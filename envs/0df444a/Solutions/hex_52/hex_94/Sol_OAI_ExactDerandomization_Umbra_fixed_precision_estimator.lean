-- Prove2me | solution 1 for OAI.ExactDerandomization.Umbra.fixed_precision_estimator
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T16:52:59.585684+00:00
-- url     : https://prove2.me/submissions/3138201b-9ed7-4c54-8783-b58786410ff1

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
import Definitions.hex_74.hex_be.Def_OAIQ527L002
import Theorems.hex_fb.hex_c6.Thm_OAI_ExactDerandomization_Umbra_TrustQ_stara
import Theorems.hex_0a.hex_62.Thm_OAI_ExactDerandomization_Umbra_TrustQ_starb
import Theorems.hex_3e.hex_c5.Thm_OAI_ExactDerandomization_Umbra_TrustQ_stard
import Theorems.hex_6a.hex_20.Thm_OAI_ExactDerandomization_Umbra_TrustQ_terrarium
import Theorems.hex_8a.hex_c4.Thm_OAI_ExactDerandomization_Vessel_Ferry_Wells_harvests

section
-- module Solutions.OAIQ527.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem dite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h
end OAICompat434

end OAI
end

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
-- module Solutions.OAIQ527.Logspace_Deterministic
attribute [-instance] _root_.OAI.ExactDerandomization.Analysis.Env.pathFin _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Counter.cond_nz _root_.OAI.ExactDerandomization.Counter.marker_left _root_.OAI.ExactDerandomization.Counter.marker_right _root_.OAI.ExactDerandomization.Counter.scan_lt _root_.OAI.ExactDerandomization.Counter.scan_zero _root_.OAI.ExactDerandomization.Counter.tweak_other _root_.OAI.ExactDerandomization.Counter.tweak_self _root_.OAI.ExactDerandomization.Counter.tweak_stay _root_.OAI.ExactDerandomization.Table.TM.reindex_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Deterministic logarithmic-space machines and their probabilistic-class inclusions. -/

namespace ExactDerandomization

theorem intervals_subset_visited (p : ℕ → ℤ) (hp0 : p 0 = 0)
    (hp : ∀ t, p t - 1 ≤ p (t + 1) ∧ p (t + 1) ≤ p t + 1) :
    ∀ t, Finset.Icc 0 (p t) ⊆ (Finset.range (t + 1)).image p ∧
      Finset.Icc (p t) 0 ⊆ (Finset.range (t + 1)).image p := by
  intro t
  induction t with
  | zero => simp [hp0]
  | succ t ih =>
    have hsub : (Finset.range (t + 1)).image p ⊆
        (Finset.range (t + 1 + 1)).image p :=
      Finset.image_subset_image (Finset.range_mono (by omega))
    have hlast : p (t + 1) ∈ (Finset.range (t + 1 + 1)).image p := by
      exact Finset.mem_image.mpr ⟨t + 1, by simp, rfl⟩
    constructor
    · intro z hz
      obtain ⟨hz0, hzp⟩ := Finset.mem_Icc.mp hz
      by_cases hzt : z ≤ p t
      · exact hsub (ih.1 (Finset.mem_Icc.mpr ⟨hz0, hzt⟩))
      · have heq : z = p (t + 1) := by have := (hp t).2; omega
        simpa [heq] using hlast
    · intro z hz
      obtain ⟨hpz, hz0⟩ := Finset.mem_Icc.mp hz
      by_cases htz : p t ≤ z
      · exact hsub (ih.2 (Finset.mem_Icc.mpr ⟨htz, hz0⟩))
      · have heq : z = p (t + 1) := by have := (hp t).1; omega
        simpa [heq] using hlast

theorem abs_le_visited_card (p : ℕ → ℤ) (hp0 : p 0 = 0)
    (hp : ∀ t, p t - 1 ≤ p (t + 1) ∧ p (t + 1) ≤ p t + 1) (t : ℕ) :
    |p t| ≤ (((Finset.range (t + 1)).image p).card : ℤ) := by
  obtain ⟨hpos, hneg⟩ := intervals_subset_visited p hp0 hp t
  have h₁ := Finset.card_le_card hpos
  have h₂ := Finset.card_le_card hneg
  rw [Int.card_Icc] at h₁ h₂
  rw [abs_le]
  omega

namespace Machine

variable {q w h : ℕ} {M : Machine q w h}

theorem workPos_step_bounds (x : Word) (coins : CoinTape) (t : ℕ) (k : Fin w) :
    (M.run x coins t).workPos k - 1 ≤ (M.run x coins (t + 1)).workPos k ∧
      (M.run x coins (t + 1)).workPos k ≤ (M.run x coins t).workPos k + 1 := by
  rw [run_succ]
  unfold step
  cases hout : M.output (M.run x coins t).state with
  | some b => simp
  | none =>
    dsimp
    unfold Direction.move
    split <;> omega

theorem workPos_abs_le_space (x : Word) (coins : CoinTape) (t : ℕ) (k : Fin w) :
    |(M.run x coins t).workPos k| ≤ (M.spaceThrough x coins t : ℤ) := by
  have hp := abs_le_visited_card (fun s => (M.run x coins s).workPos k)
    (by rfl) (fun s => M.workPos_step_bounds x coins s k) t
  have hcard : ((Finset.range (t + 1)).image
      (fun s => (M.run x coins s).workPos k)).card ≤ M.spaceThrough x coins t := by
    unfold spaceThrough
    exact Finset.single_le_sum
      (f := fun k : Fin w => ((Finset.range (t + 1)).image
        (fun s => (M.run x coins s).workPos k)).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  exact hp.trans (by exact_mod_cast hcard)

theorem work_eq_false_outside {x : Word} {coins : CoinTape} {s : ℕ}
    (hspace : ∀ t, M.spaceThrough x coins t ≤ s) (t : ℕ) (k : Fin w) (z : ℤ)
    (hz : (s : ℤ) < |z|) : (M.run x coins t).work k z = false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hpos : |(M.run x coins t).workPos k| ≤ (s : ℤ) :=
      (M.workPos_abs_le_space x coins t k).trans (by exact_mod_cast hspace t)
    have hne : z ≠ (M.run x coins t).workPos k := by
      intro heq
      rw [heq] at hz
      exact (not_lt_of_ge hpos) hz
    rw [run_succ]
    unfold step
    cases hout : M.output (M.run x coins t).state <;> simp [hne, ih]

end Machine

theorem two_pow_clog_le (n : ℕ) : 2 ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 2) := by
  have hpos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by omega) (by omega)
  have hlt := Nat.pow_pred_clog_lt_self (by omega : 1 < 2) (by omega : 1 < n + 2)
  simp only [Nat.pred_eq_sub_one] at hlt
  calc
    2 ^ Nat.clog 2 (n + 2) = 2 ^ (Nat.clog 2 (n + 2) - 1 + 1) := by
      congr 1
    _ = 2 ^ (Nat.clog 2 (n + 2) - 1) * 2 := pow_succ _ _
    _ ≤ 2 * (n + 2) := by omega

end ExactDerandomization

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_RecursivePrograms
attribute [-instance] _root_.OAI.ExactDerandomization.Analysis.Env.pathFin _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD _root_.OAI.ExactDerandomization.Relay.instWireInt
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.Reed.Board.centeral _root_.OAI.ExactDerandomization.Reed.Board.numbers _root_.OAI.ExactDerandomization.Sub.Jet.aft_tug _root_.OAI.ExactDerandomization.Sub.decname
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

namespace ExactDerandomization.Relay
open Counter

lemma mesh_length (l) : l.length < mesh l:=by
    induction l with
    | nil=>simp [mesh]
    | cons a l ih=> exact lt_of_le_of_lt ih (cord_fine a (mesh l)).1
lemma mesh_pos (l) : 1≤ mesh l:= (Nat.zero_le _).trans_lt (mesh_length l)
lemma measure_mesh (a l) : lb (mesh (a::l))=lb (mesh l)+(2*lb a+1) :=
    lb_cord _ _ (mesh_pos l)

lemma mesh_append (l r) : lb (mesh (l++r))+1=lb (mesh l)+lb (mesh r) := by
   induction l with
   | nil=> simp [mesh,lb_one,Nat.add_comm]
   | cons v l ih=>
     simp only [List.cons_append,measure_mesh]
     omega
lemma Scan.start {l g a v y} (h:Scan l g a v y) : a≤l := by cases h <;> assumption

lemma forNat_cons {α} (f:α→α) (x : α) (n : ℕ) :
    forNat (fun _=>f) x (n+1)=forNat (fun _=>f) (f x) n := by
   induction n with
   | zero=> rfl
   | succ n ih=>
     rw [forNat,ih]
     rfl

lemma exact_ebb {α} {f:PT (α×ℕ×ℕ) ℕ} {x lim load l a y z}
   (h:Scan lim (fun v w=> f x (a,v,w)) z l y) (e:mesh l≤load) (n:ℕ) (hh:l.length≤ n) :
   forNat (fun _ v=>ebb f x a lim load v) (mesh l,z) n=(1,y) := by
   induction h generalizing n with
   | @nil z h=>
     induction n with
     | zero=> rfl
     | succ n ih=>
       simp only [forNat,ih (by simp)]
       simp [ebb]
   | @cons u v l y h g ih=>
     cases n with
     | zero=> simp at hh
     | succ n=>
       let a0:=mesh (v::l)
       change mesh (v::l)≤ load at e
       have he := cord_fine v (mesh l)
       have ht : ¬mesh (v::l) ≤ 1 := not_le_of_gt he.2.2
       have hh1 : mesh l≤load := he.1.le.trans e
       rw [forNat_cons]
       change forNat _ (ebb f x a lim load (mesh (v::l),u)) n=_
       change ¬cord v (mesh l) ≤ 1 at ht
       unfold ebb; simp only [ht,mesh, ↓reduceIte,fore_cord,aft_cord,min_eq_right hh1,min_eq_right g.start]
       exact ih hh1 n (by simpa using hh)

lemma exact_sweep {α} {f : PT (α×ℕ×ℕ) ℕ} {r z lim : PT α ℕ} {x a l y}
    (h:Scan (lim x a) (fun i j=> f x (a,i,j)) (z x a) l y)
    (e:r x a=mesh l) :
   sweep f r z lim x a=y := by
   unfold sweep; rw [e,min_eq_right h.start]
   rw [exact_ebb h le_rfl _ (mesh_length _).le]

lemma backscan (l r:List ℕ) (lim) (h:2^lb (mesh (l++r)) ≤ lim) :
    Scan lim cord (mesh r) l (mesh (l.reverse++r)) := by
   induction l generalizing r with
   | nil=>
     simp only [List.nil_append,List.reverse_nil]
     exact .nil ((below _).le.trans (by simpa using h))
   | cons a l ih=>
     have he r : lb (mesh l)+lb (mesh r)=lb (mesh (l++r))+1 := (mesh_append l r).symm
     have hs : List.reverse (a::l)++r=l.reverse++(a::r) :=by simp
     have hu : lb (mesh r) ≤ lb (mesh ((a::l)++r)) := by
       simp only [List.cons_append,measure_mesh]
       have := he r; have h1:=lb_pos (mesh l); omega
     rw [hs]
     apply Scan.cons ((below (mesh r)).le.trans ((Nat.pow_le_pow_right Nat.zero_lt_two hu).trans h))
     apply ih (a::r)
     have hw : lb (mesh (l++a::r))=lb (mesh ((a::l)++r)) := by
        have h1:=he (a::r)
        rw [measure_mesh] at h1
        simp only [List.cons_append,measure_mesh]
        have := he r; omega
     rw [hw]; exact h

lemma windback_mesh (x) (l:List ℕ) : windback x (mesh l)=mesh l.reverse := by
   have h:=backscan l [] (caplen (mesh l)) (by simp [caplen])
   exact exact_sweep (by simpa only [List.append_nil,mesh] using h) rfl

end ExactDerandomization.Relay

end

section

/-!
A recursive fixed program interface (only for algorithms whose
space certificates include the suspended calls). The replayed child
query is computed from the caller's tuple and suspended record. In
particular that recipe has **no** access to the caller's shared cursor.
Computed through already uniform functions (LF), charging those as
ephemeral scratch of log magnitude. -/
namespace ExactDerandomization.Relay
open Counter

lemma Boots.fits {x F main q p a b} (h:Boots x F main q p a b) :
    F.atm q a ∧ F.atm q b:= by induction h <;> grind

namespace Grid
variable (r:Grid)

lemma Route.fits {r x F q i a j b} (h:Route r x F q i a j b) :
    i ≤ r.slot ∧ j ≤ r.slot ∧ F.atm q a ∧ F.atm q b:= by induction h <;> grind

end Grid

namespace Cog

lemma lays {r:Grid} {x F main} (m : Body main→ℕ)
   (hl:∀ i,m i ≤ r.slot) (he : ∀ i,r.prog (m i)=code main m 0 i)
   (hs : m (first main)=r.entry)
   {q p a b} (h:Boots x F main q p a b) (v:Body p → ℕ) (t:ℕ)
   (hu:∀ i,v i ≤ r.slot) (ht:t ≤ r.slot) (hh:∀ i,r.prog (v i)=code p v t i) :
    r.Route x F q (v (first p)) a t b := by
   induction h generalizing t with
   | edit e ha hb=> exact .edit (hh _) e (hu _) ht ha hb
   | toss u y ha hb h j ih=>
     exact .toss (hh _) u y (hu _) ht ha hb h (by rw [← hs]; exact ih m _ hl (Nat.zero_le _) he)
   | @seq q p z a b c h1 h2 ih1 ih2=>
     exact .seq (ih1 (fun i=> v (Sum.inl i)) _ (fun i=>hu _) (hu (Sum.inr (first z)))
                        (fun i=>hh (Sum.inl i)))
                (ih2 (fun i=>v (Sum.inr i)) t (fun i=>hu _) ht (fun i=>hh (Sum.inr i)))
   | @yes q f p z a b e h ih=>
     have hh1:= ih (fun i=>v (Sum.inr (Sum.inl i))) t (fun i=>hu _) ht (fun i=>hh (.inr (.inl i)))
     exact .seq (.fork (hh _) (ite_eq_left e) (hu _) (hu _) h.fits.1) hh1
   | @no q f p z a b e h ih=>
     have hh1:= ih (fun i=>v (Sum.inr (Sum.inr i))) t (fun i=>hu _) ht (fun i=>hh (.inr (.inr i)))
     exact .seq (.fork (hh _) (ite_eq_right (by simp [e])) (hu _) (hu _) h.fits.1) hh1
   | @more q f p a b c e h g ih1 ih2=>
     have hh2:= ih1 (fun i=>v (Sum.inr i)) (v (Sum.inl ())) (fun i=>hu _) (hu _)
           (fun i=> hh (.inr i))
     exact .seq (.fork (hh _) (ite_eq_left e) (hu _) (hu _) h.fits.1) (.seq hh2 (ih2 v t hu ht hh))
   | lend e h=> exact .fork (hh _) (ite_eq_right (by simp [e])) (hu _) ht h

lemma room (p:Cog) :
    ∃ r:Grid, ∀ {x F q a b}, Boots x F p q p a b → r.Route x F q r.entry a 0 b := by
   classical
   let:=Fintype.ofFinite (Body p)
   let e:=Fintype.equivFin (Body p)
   let n:=Fintype.card (Body p)
   let m : Body p→ℕ :=fun i=> (e i).val+1
   let f : ℕ→ Act := fun i=> if h : i<n+1∧i≠0 then code p m 0 (e.symm ⟨i-1,by omega⟩)
                                                 else .rest
   have hl (i) : m i≤ n := (e i).isLt
   let r:Grid:=⟨n,m (first p),f,hl _,by simp [f],fun i hi=> by
                                      exact dite_eq_right (by omega)⟩
   have he(i) : f (m i)=code p m 0 i := by
       unfold f
       have hz : m i<n+1∧m i≠0 := ⟨by have:=hl i; omega,Nat.succ_ne_zero _⟩
       rw [dite_eq_left hz]
       congr 1; simp [m,e]
   exact ⟨r,fun {_ _ _ _ _} h=> lays (r:=r) m hl he rfl h m 0 hl (Nat.zero_le n) he⟩

end Cog
end ExactDerandomization.Relay

end

section

namespace ExactDerandomization.Relay
open Counter
namespace Grid
variable (r:Grid)

/-- finite branch selection -/
lemma numerous {α β : Type} [Wire α] [Wire β] (f: Act→ PT α β)
   (h:∀ p,Kn (f p)) (n:PT α ℕ) (hn:Kn n) :
    Kn (fun x a=> f (r.prog (n x a)) x a) := by
  classical
  have he(k) :
     Kn (fun x a=> if n x a<k then f (r.prog (n x a)) x a else f .rest x a) := by
     induction k with
     | zero=> simpa using h .rest
     | succ k ih=>
       convert hn.cond_eq (Kn.fix k) (h (r.prog k)) ih using 1
       all_goals try with_reducible_and_instances rfl
       ext x a
       by_cases hn:n x a=k <;> simp [hn] ; grind
  convert he (r.slot+1) using 1
  all_goals try with_reducible_and_instances rfl
  ext x a
  split
  · rfl
  · rw [r.dome _ (by omega)]

lemma fameK {α} [Wire α] (h k: PT α ℕ) (hs:Kn h) (he:Kn k) :
     Kn (fun x a=> r.fame x (h x a) (k x a)) := by
   let p : PT α (ℕ×ℕ):= fun x a=>dec (h x a)
   have hp : Kn p := Kn.unpack.comp hs
   let f (v:Act) : PT α ℕ:=fun x a=> match v with
     | .toss q _ _=> q.f x (k x a,(p x a).2)
     | _=>0
   apply r.numerous f ?_ _ hp.left
   intro j; cases j <;> first| exact Kn.fix _ | next p1 _ _=> exact p1.runs.comp (he.tuple hp.right)
lemma replayK : Kn r.replay := Kn.sweepK _ _ _ _
      (r.fameK _ _ Kn.next.left Kn.next.right)
      (Kn.windbackK.comp Kn.next) Kn.first.right Kn.first.left

lemma rollK : Kn r.roll := by
   have h0 : Kn (fun (_:Word) (a: Carrier)=> a.1) := Kn.first
   have h1 : Kn (fun (_:Word) (a: Carrier)=> a.2) := Kn.next
   have h2 : Kn (fun (_:Word) (a: Carrier)=> a.2.2.1) := h1.right.left
   have he : Kn (fun (_:Word) (a: Carrier)=> (dec (fore a.2.2.1):ℕ×ℕ)) :=
            Kn.unpack.comp h2.top
   apply h1.left.cond_eq (Kn.fix _)
      (h2.cond_le (Kn.fix _) h1 (r.numerous r.recede _ _ he.left))
      (r.numerous r.advance _ _ h1.left)
   · intro p
     cases p
     · exact h1
     · exact h1
     · next _ p i => exact (Kn.fix i).tuple (h2.tail.tuple
                      (p.runs.comp (((r.replayK.comp (h0.tuple h2.tail)).tuple he.right).tuple
                                    h1.right.right)))
     · exact h1
   intro p
   have hx := (r.replayK.comp (h0.tuple h2)).tuple h1.right.right
   cases p
   · next p i=> exact (Kn.fix i).tuple (h2.tuple (p.runs.comp hx))
   · next p i j => exact ((p.runs.comp hx).cond (Kn.fix i) (Kn.fix j)).tuple
                             (h2.tuple h1.right.right)
   · exact (Kn.fix r.entry).tuple
        (((Kn.wash.comp (h1.left.tuple h1.right.right.left)).push h2).tuple
            ((Kn.fix 0).tuple h1.right.right.right))
   · exact h1

lemma Scan.snatch {lim f x l q p a} (h:Scan lim f x l q) (hz: f a q=p) (hh:p≤lim) :
    Scan lim f x (l++[a]) p := by
   induction h
   · rw [← hz]; exact .cons (by assumption) (.nil (by omega))
   · apply Scan.cons (by assumption); apply_rules

lemma replay_s {x U q0 s q} (h:Scan U (r.fame x) q0 s.reverse q) :
   r.replay x ((U,q0),mesh s)=q :=
   exact_sweep (l:=s.reverse) h (windback_mesh ..)

lemma parked (x h a) : r.roll x (h,(0,1,a))=(0,1,a):=by simp [roll]

end Grid
end ExactDerandomization.Relay

end

section

namespace ExactDerandomization.Relay

lemma WPath.seq {α} {p:α→Prop} {g x y z} (h : WPath p g x y) (e:WPath p g y z): WPath p g x z := by
   induction h with | start=> exact e | next h g e ih=> exact .next h g (ih (by assumption))

namespace Grid
variable (r:Grid)

lemma elbow_hi : 1 ≤ r.elbow := by unfold elbow; omega

lemma seats {F : Fare} {U q0 q s i a} (h:lb (mesh s)+r.elbow*F.meter q≤1+r.elbow*F.meter q0)
    (ht:i ≤ r.slot) (hf:F.atm q a)
    (hp:2^(F.meter q0) ≤ U) (hs:F.limit ≤ U) :
    r.fitsM U (i,mesh s,a) := by
   have hu:=lb_mono hp; rw [lb_shift] at hu
   have he:= r.elbow_hi
   have hm: F.meter q≤F.meter q0 := by
       have hz:=mesh_pos s
       have hb:=lb_pos (mesh s)
       nlinarith
   have hey:=lb_mono ht
   obtain ⟨ha,hb,hc⟩:=hf
   have hec:=lb_mono (hb.trans hs)
   have hx:=measure_pair i (mesh s,a)
   have hz:=measure_pair (mesh s) a
   have hh:=measure_pair a.1 a.2
   have hh0:=lb_pos U; have hg:=lb_pos r.slot
   change measure a≤2*lb a.1+lb a.2+2 at hh
   change measure (i,mesh s,a) ≤ 2*lb i+measure (mesh s,a)+2 at hx
   change measure (mesh s,a) ≤ 2*lb (mesh s)+measure a+2 at hz
   have hk : measure (i,mesh s,a) ≤ lb U*(10*r.elbow) :=by
       unfold elbow at *
       nlinarith [Nat.mul_le_mul_right (lb U) (show 1 ≤ lb r.slot from hg),
           Nat.mul_le_mul_left (10*(lb r.slot+1)) hu]
   exact le_trans (below _).le ((Nat.pow_le_pow_right Nat.zero_lt_two hk).trans_eq (by
      unfold rooms caplen; rw [pow_mul]))

lemma extends_by {F : Fare} {q0 q s i a q'} (h:lb (mesh s)+r.elbow*F.meter q≤1+r.elbow*F.meter q0)
    (ht:i ≤ r.slot) (hf:F.pull q a q') :
    lb (mesh (enc (i,a)::s))+r.elbow*F.meter q'≤1+r.elbow*F.meter q0 := by
   have h2 : lb (enc (i,a)) ≤ 2*lb i+lb a+2:=measure_pair i a
   have h3:=lb_mono ht
   rw [measure_mesh]
   unfold Fare.pull at hf
   have hp:=Nat.mul_le_mul_left r.elbow hf
   have he:=lb_pos a; have ht1:=lb_pos r.slot
   unfold elbow at *
   nlinarith

theorem journey {F : Fare} {x q0 U}
    (hp:2^(F.meter q0) ≤ U) (hs:F.limit ≤ U)
    {q i a j b} (h:r.Route x F q i a j b) {s}
    (hh:Scan U (r.fame x) q0 s.reverse q)
    (hz:lb (mesh s)+r.elbow*F.meter q≤1+r.elbow*F.meter q0) :
    WPath (r.fitsM U) (fun a=> r.roll x ((U,q0),a))
      (i,mesh s,a) (j,mesh s,b) := by
   induction h generalizing s with
   | @edit q i a j b f e l hi hj ha hb=>
     refine .next (r.seats hz hi ha hp hs) ?_ (.start (r.seats hz hj hb hp hs))
     have hk : i≠0 := fun hv=>by subst i; rw [r.shut] at e; contradiction
     simp [roll,advance,hk,e,r.replay_s hh,l]
   | @fork q i a j f s' t e l hi hj ha=>
     refine .next (r.seats hz hi ha hp hs) ?_ (.start (r.seats hz hj ha hp hs))
     have hk : i≠0 := fun hv=>by subst i; rw [r.shut] at e; contradiction
     simp [roll,advance,hk,e,r.replay_s hh,l]
   | @toss q i a j b q' a' p e he hl hu hi hj ha hb hf hm ih=>
     let w:= enc (i,a.1)
     have h1 : lb (mesh (w::s))+r.elbow*F.meter q'≤1+r.elbow*F.meter q0 :=r.extends_by hz hi hf
     have h2 : Scan U (r.fame x) q0 (w::s).reverse q':=by
          rw [List.reverse_cons]
          exact Scan.snatch hh (by simp [w,fame,he,hl]) (hm.fits.2.2.1.1.trans hs)
     have h3:= ih h2 h1
     refine .next (r.seats hz hi ha hp hs) ?_
         (h3.seq (.next (r.seats h1 (Nat.zero_le _) hm.fits.2.2.2 hp hs)
                          ?_ (.start (r.seats hz hj hb hp hs))))
     · have hk : i≠0 := fun hv=>by subst i; rw [r.shut] at he; contradiction
       simp [roll,advance,mesh,hk,he,w]
     have he1 : ¬(cord w (mesh s) ≤ 1):= not_le_of_gt (cord_fine ..).2.2
     simp only [roll,ite_true, if_true,recede,mesh,he1,ite_false, if_false,fore_cord,aft_cord,w,dec_round,he,r.replay_s hh,hu]
   | seq _ _ ih ig => exact (ih hh hz).seq (ig hh hz)

end Grid
end ExactDerandomization.Relay

end

section

namespace ExactDerandomization.Relay
open Counter

lemma forever {f:ℕ→ℕ} {y z : ℕ} (h:f z=z) {j n} (hz:hitloop f y j=z) (hh:j≤ n) :
    hitloop f y n=z := by induction n,hh using Nat.le_induction <;> simp_all [hitloop,forNat]

lemma quick {f:ℕ→ℕ} {L x y}
   (hh:x≤L) (h:∀ n,f n≤L) (he:f y=y) (hr:∃ j,hitloop f x j=y) :
   hitloop f x L=y := by
   let j:=Nat.find hr
   have hz: hitloop f x j=y:= Nat.find_spec hr
   apply forever he hz
   have hv : Function.Injective (fun i : Fin (j+1)=>hitloop f x i.val) := by
      have hz1 {u v : Fin (j+1)} (ht:u<v) : hitloop f x u.val≠hitloop f x v.val := by
        intro hs
        have he1 (n:ℕ) : hitloop f x (u.val+n)=hitloop f x (v.val+n) := by
           induction n with
           | zero=> simpa using hs
           | succ n ih=>
             unfold hitloop at *; rw [show u.val+(n+1)=u.val+n+1 by omega,
                  show v.val+(n+1)=v.val+n+1 by omega,forNat,forNat,ih]
        have hx:= he1 (j-v.val)
        rw [show v.val+(j-v.val)=j by have:=v.isLt; omega,hz] at hx
        have hg:j≤u.val+(j-v.val):= Nat.find_min' hr hx
        have ht1:=v.isLt; exact (by change u.val < v.val at ht; omega)
      intro i v h; rcases lt_trichotomy i v with ht|ht|ht
      · exact (hz1 ht h).elim
      · exact ht
      · exact (hz1 ht h.symm).elim
   have hu (n) : hitloop f x n≤L:= by cases n; exact hh; exact h _
   let w : Fin (j+1)→ Fin (L+1) := fun i=>⟨_,Nat.lt_succ_of_le (hu i.val)⟩
   have he := Fintype.card_le_of_injective w fun i v hz=> hv (congrArg Fin.val hz)
   simpa using he

variable {α} [Wire α]

lemma WPath.clipIter {a b:α} {f L} (h:WPath (fun i:α=> enc i≤L) f a b) :
   enc a≤L ∧ enc b≤L ∧ ∃ j,hitloop (fun i=> min L (enc (f (dec i)))) (enc a) j=enc b := by
   induction h with
   | start ha=> exact ⟨ha,ha,0,rfl⟩
   | @next a v b ha he h ih=>
     obtain ⟨hv,hb,j,hz⟩:=ih
     refine ⟨ha,hb,j+1,?_⟩
     unfold hitloop; rw [forNat_cons,Wire.eq,he,min_eq_right hv]; exact hz

namespace Grid
variable (r:Grid)

lemma runK : Kn r.run := by
   let L : PT Job ℕ:=fun _ a=>r.rooms a.1.1
   have e : Kn L:= Kn.power (10*r.elbow) (Kn.caplenK.comp Kn.first.left)
   let z : PT Job Motor :=fun _ a=>(r.entry,1,a.2)
   have he: Kn z:= (Kn.fix _).tuple ((Kn.fix _).tuple Kn.next)
   let f : PT (Job×ℕ×ℕ) ℕ:= fun x a=> min (L x a.1) (enc (r.roll x (a.1.1,dec a.2.2)))
   have ht : Kn f:= (e.comp Kn.first).small
            (Kn.wash.comp (r.rollK.comp (Kn.first.left.tuple (Kn.unpack.comp Kn.next.right))))
   have hh:= Kn.stroll f L _ L ht e (e.small (Kn.wash.comp he)) e (by
      intro x a j _
      cases j <;> exact min_le_left _ _)
   exact ((Kn.unpack (α:=Motor)).comp hh).right.right

lemma actual {x q F a b U} (ht:r.Route x F q r.entry a 0 b)
   (hu : 2^(F.meter q) ≤ U) (hv:F.limit≤U) : r.run x ((U,q),a)=b := by
   have hh : Scan U (r.fame x) q ([]:List ℕ) q := .nil (ht.fits.2.2.1.1.trans hv)
   have h:= r.journey hu hv ht (s:=[]) hh (by change lb 1+_≤_; rw [lb_one])
   obtain ⟨e,f,g⟩:=h.clipIter
   change enc (0,(1:ℕ),b)≤_ at f
   have he0 : min (r.rooms U) (enc (r.roll x ((U,q),
        dec (enc (0,(1:ℕ),b))))) = enc (0,(1:ℕ),b) := by
      rw [dec_round,r.parked,min_eq_right f]
   have he := quick e (fun i=> min_le_left (r.rooms U) (enc (r.roll x ((U,q),dec i))))
            he0 g
   unfold run
   dsimp only
   rw [min_eq_right (show enc (r.entry,(1:ℕ),a) ≤ r.rooms U from e)]
   change ((dec (hitloop _ (enc (r.entry,mesh [],a)) (r.rooms U)):Motor).2.2)=b
   rw [he,dec_round]

end Grid

/-- Compilation of simultaneous stack certificates. Partial logspace
function extension on all certified executions. -/
theorem realization (main:Cog) : ∃ f : PT Grid.Job Site, Kn f ∧ ∀ {x U F q a b},
   2^(F.meter q) ≤ U → F.limit ≤ U → Boots x F main q main a b →
    f x ((U,q),a)=b := by
   obtain ⟨r,h⟩:=main.room
   exact ⟨r.run,r.runK,fun ht he hz=> r.actual (h hz) ht he⟩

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
-- module Solutions.OAIQ527.Logspace_ContourTraversal
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD _root_.OAI.ExactDerandomization.Relay.instWireInt
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.Reed.Board.centeral _root_.OAI.ExactDerandomization.Reed.Board.numbers _root_.OAI.ExactDerandomization.Sub.decname
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Contour traversal of finite functional graphs with explicit predecessor enumeration.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-!
Contour on a functional graph with raw-name-labelled cursor nodes.
Include slots for absent incidences. This enables scanning arbitrary raw
program records of comparable size for predecessors; incidence
alphabets at this graph layer need not be bounded by constants. -/
namespace ExactDerandomization.Swirl
open Relay Finset

namespace Fir
variable (g:Fir)

lemma forward {x} (h:g.live x) : g.live (g.roll x) ∧ g.fold (g.roll x)=x := by
   rcases x with ⟨p,i⟩; obtain ⟨hz,ht⟩:=h
   change i≤g.broad p at ht
   change p∈g.V at hz
   by_cases hi:i<g.broad p
   · cases he:g.kid p i with
     | none=> simp [live,roll,fold,hi,he,hz]
     | some y=>
       obtain ⟨ha,hb,hc⟩:=g.pairK p hz i he
       simp [live,roll,fold,hi,he,hb,hc,ha]
   cases he:g.up p with
   | none=> simp [live,roll,fold,hz,hi,he]; omega
   | some y=>
      obtain ⟨ha,hb,hc,hd⟩:=g.pairU p hz he
      change p.1<g.broad y at hc
      simp [live,roll,fold,hi,he,ha,hd]; omega

lemma Flight.on {g:Fir} {S n x} (h:g.Flight S n x):x∈g.V:=by cases h <;> assumption
lemma Flight.unique {g:Fir} {S n m x} (h:g.Flight S n x) (e:g.Flight S m x) (ha:g.up S=none) : m=n := by
   induction h generalizing m with
   | node hx =>
     cases e <;> simp_all
   | above hx hh hk ih=> cases e <;> simp_all

lemma quota {S} (hs:g.up S=none) : ∃ d, ∀ {x n},g.Flight S n x → n≤d := by
  classical
  have he (p : Finset Dot) : ∃ d, ∀ {x n},x∈p → g.Flight S n x → n≤d := by
     induction p using Finset.induction_on with
     | empty=> exact ⟨0, by simp⟩
     | @insert a p ha ih=>
       obtain ⟨d,h⟩:=ih
       by_cases hh:∃ n,g.Flight S n a
       · obtain ⟨n,hk⟩:=hh
         refine ⟨n+d,fun {x i} hu hm=>?_⟩
         obtain rfl|hz:=mem_insert.1 hu
         · rw [Flight.unique hk hm hs]; omega
         have he:= h hz hm; omega
       refine ⟨d,fun {x i} hu hm=>h ?_ hm⟩
       obtain rfl|hz:=mem_insert.1 hu
       · exact (hh ⟨i,hm⟩).elim
       exact hz
  obtain ⟨d,hk⟩:=he g.V; exact ⟨d,fun {_ _} h=>hk h.on h⟩

lemma rise {S p} (hS:g.up S=none) (h:g.nest S p):g.nest S (g.roll p):= by
   have he:=g.forward h.1; refine ⟨he.1,?_⟩
   rcases p with ⟨v,i⟩
   obtain ⟨hz,n,h⟩:=h
   change g.Flight S n v at h
   by_cases hk:i<g.broad v
   · cases hu:g.kid v i with
     | none=> simp [roll,hk,hu]; exact ⟨n,h⟩
     | some x=>
       obtain ⟨ha,hb,-⟩:=g.pairK v hz.1 i hu
       simp [roll,hk,hu]; exact ⟨_,.above ha hb h⟩
   cases e:g.up v with
   | none=> simp [roll,hk,e]; exact ⟨n,h⟩
   | some w=>
      simp [roll,hk,e]
      cases h with
      | node=> simp_all
      | @above i v hx hv hw=> simp_all; aesop

end Fir

section
variable {α:Type} (f:α → α)
lemma laps (v i j): lap f v (i+j)=lap f (lap f v i) j := by
   induction j with | zero=> simp [lap] | succ j ih=> rw [← add_assoc,lap,ih,lap]

lemma Link.seq {f x y z} (h:Link (α:=α) f x y) (e:Link f y z):Link f x z:=by
   obtain ⟨i,rfl⟩:=h; obtain ⟨j,rfl⟩:=e; exact ⟨_,laps ..⟩
lemma same (x:α) : Link f x x:=⟨0,rfl⟩
lemma ride {x y} (h:f x=y): Link f x y:=⟨1,h⟩
end

namespace Fir
variable (g:Fir)

lemma between {S} (hs:g.up S=none) :
    ∀ {n x},g.Flight S n x  →  ∀ i, i≤g.broad x  →
                   Link g.roll (x,0) (x,i) := by
   obtain ⟨d,h⟩:=g.quota hs
   suffices ht:∀ j {n x}, d ≤ n+j → g.Flight S n x  →
       ∀ i,i≤g.broad x → Link g.roll (x,0) (x,i) by
     exact fun {_ _} e => ht d (by omega) e
   intro j
   induction j with
   | zero=>
      intro n x hh he i ha
      induction i with
      | zero=> exact same ..
      | succ i ih=>
        apply Link.seq (ih (by omega))
        have hi:i<g.broad x:=by omega
        cases hz:g.kid x i with
        | none=> apply ride; simp [roll,hz,hi]
        | some y=>
          obtain ⟨h1,h2,h3⟩:=g.pairK x he.on i hz
          have hk:=h (Flight.above h1 h2 he); omega
   | succ j ih=>
      intro n x hh he i ha
      induction i with
      | zero=> exact same ..
      | succ i hi=>
         apply Link.seq (hi (by omega))
         have hi:i<g.broad x:=by omega
         cases hz:g.kid x i with
         | none=> apply ride; simp [roll,hz,hi]
         | some y=>
           obtain ⟨h1,h2,h3⟩:=g.pairK x he.on i hz
           have hy:= ih (show d ≤ n+1+j by omega) (Flight.above h1 h2 he) (g.broad y) le_rfl
           exact .seq (ride _ (by simp [roll,hz,hi])) (.seq hy (ride _ (by simp [roll,h2,h3])))

lemma orbit {S p} (hs:g.up S=none) (h:g.nest S p) :
    Link g.roll (S,0) p := by
   rcases p with ⟨x,i⟩; obtain ⟨hx,n,h⟩:=h
   change g.Flight S n x at h
   apply Link.seq _ (g.between hs h _ hx.2)
   clear hx
   induction h with
   | node=> exact same ..
   | @above n y x hx he hy ih=>
     obtain ⟨ha,hb,hc,hd⟩:=g.pairU x hx he
     exact .seq ih (.seq (g.between hs hy _ hc.le) (ride _ (by
           simp [roll,hc,broad,hd])))
lemma whirl {S} (hs:S∈g.V) (hh:g.up S=none) :
    ∃ n, lap g.roll (S,0) (n+1)=(S,0) := by
   obtain ⟨i,hi⟩:=g.between hh (Flight.node hs) (g.broad S) le_rfl
   exact ⟨i,by rw [lap,hi]; simp [roll,hh]⟩

end Fir
end ExactDerandomization.Swirl

end

section

namespace ExactDerandomization.Swirl
open Relay

variable {α:Type}

namespace Stripe
variable {r w : α→α→Prop}

lemma joins {x y z l m} (h:Stripe r x l y) (e:Stripe r y m z):Stripe r x (l++y::m) z:=by
   induction h with
   | run hp=>exact .hook hp e
   | hook hz _ ih=> exact .hook hz (ih (by assumption))

lemma both {x u l} (h:Stripe r x u l)
    (hr:∀ a b,r a b → w b a) : Stripe w l u.reverse x := by
   induction h with
   | run h=> exact .run (hr _ _ h)
   | hook h e ih=>
     rw [List.reverse_cons]
     exact joins ih (.run (hr _ _ h))

lemma every {x l y} (h:Stripe r x l y) (hz:∀ x y,r x y → w x y):
    Stripe w x l y := by induction h with
    | run h=> exact .run (hz _ _ h)
    | hook h _ ih=> exact .hook (hz _ _ h) ih

lemma sever {x y z a b} (h:Stripe r x (a++z::b) y):
    Stripe r x a z ∧ Stripe r z b y := by
   induction a generalizing x with
   | nil=> cases h with | hook u v=> exact ⟨.run u,v⟩
   | cons j a ih=>
     cases h with
     | hook u v=>
       obtain ⟨hv,hw⟩:=ih v; exact ⟨.hook u hv,hw⟩

end Stripe

lemma stripes {r:α→α→Prop} {x y l} (h:Stripe r x l y) (v:α→Bool) (e:v y=true):
    Stripe (Flare r v) x (l.filter v) y:= by
   induction h with
   | run hz=> exact .run (.arrive hz e)
   | @hook x a y l h t ih=>
     specialize ih e
     by_cases ht:v a=true
     · simp [ht]; exact .hook (.arrive h ht) ih
     replace ht:v a=false:=by simp_all
     rw [List.filter_cons_of_neg]; swap; simp [ht]
     generalize he:l.filter v=m at *
     cases ih with
     | run ha=> exact .run (.climb h ht ha)
     | hook ha hb=> exact .hook (.climb h ht ha) hb

namespace Rope
variable (f:α→α)

lemma before (x i) : lap f x (i+1) = lap f (f x) i:= by
   rw [show i+1=1+i by omega,laps]; rfl

lemma paid (S : α→Prop) (h:∀ i,S i→ S (f i))
   (x:α) (e:S x) (n) :
   Stripe (fun i j=> S i ∧ f i=j) x (rope f x n) (lap f x (n+1)):= by
   induction n generalizing x with
   | zero=> exact .run ⟨e,rfl⟩
   | succ n ih=>
      rw [rope,before]
      exact .hook ⟨e,rfl⟩ (ih _ (h _ e))

lemma sat {x y:α} {n} : y∈rope f x n ↔ ∃ i<n,lap f x (i+1)=y:= by
   induction n generalizing x with
   | zero=> simp [rope]
   | succ n ih=>
     simp only [rope,List.mem_cons,ih]
     constructor
     · rintro (rfl|⟨i,hi,e⟩)
       · exact ⟨0,by omega,rfl⟩
       exact ⟨i+1,by omega,(before f x (i+1)).trans e⟩
     rintro ⟨i,h,e⟩; cases i with
     | zero=>left; exact e.symm
     | succ i=> exact Or.inr ⟨i,by omega,(before f x (i+1)).symm.trans e⟩

lemma repeatZ {x:α} {n} (h:lap f x (n+1)=x) (i:ℕ) :
    ∃ j, j≤n∧ lap f x j=lap f x i:= by
   induction i using Nat.strong_induction_on with | h i ih =>
    by_cases he:i≤n
    · exact ⟨i,he,rfl⟩
    have hu : n+1+(i-(n+1))=i := by omega
    obtain ⟨j,hj,hk⟩:= ih (i-(n+1)) (by omega)
    refine ⟨j,hj,hk.trans ?_⟩
    exact (calc
        lap f x i= _ := congrArg _ hu.symm
        _= lap f (lap f x (n+1)) (i-(n+1)):=laps ..
        _= _:=by rw [h]).symm

lemma clean {x:α} {n} (h: ∀ j, j≤n → ∀ i<j, lap f x i≠lap f x j) :
    (x::rope f x n).Nodup:=by
   induction n generalizing x with
   | zero=> simp [rope]
   | succ n ih=>
     refine List.nodup_cons.2 ⟨?_,?_⟩
     · intro hz; obtain ⟨i,hi,e⟩:= (sat _).1 hz
       exact h _ hi 0 (by omega) e.symm
     rw [rope]; apply ih
     intro j hj i hi
     rw [← before,← before]
     exact h (j+1) (by omega) (i+1) (by omega)

lemma cutpoint {S:α→Prop} {x} (hh:S x) (hz:∀ a,S a → S (f a))
   (hr : ∀ a,S a → Link f x a) (he:∃ n,lap f x (n+1)=x) :
   ∃ l, (x::l).Nodup ∧ (∀ a,a∈x::l ↔ S a) ∧ Stripe (fun i j=> S i ∧ f i=j) x l x:= by
  classical
  let n:=Nat.find he
  have hp:lap f x (n+1)=x:= Nat.find_spec he
  refine ⟨rope f x n,clean _ ?_,fun a=>?_,by
    have hh:=paid f S hz x hh n; rw [hp] at hh; exact hh⟩
  · intro j hj i hi h
    have e1 : lap f x (i+(n+1-j))=x := by
       rw [laps,h,← laps,show j+(n+1-j)=n+1 by omega,hp]
    have ht := Nat.find_min' he (show lap f x (i+(n-j)+1)=x by
                      rw [show i+(n-j)+1=i+(n+1-j) by omega,e1])
    change n≤_ at ht
    omega
  · rw [List.mem_cons,sat]
    have ht(i): S (lap f x i):=by induction i with | zero=>exact hh | succ i ih=> exact hz _ ih
    constructor
    · rintro (rfl|⟨i,hj,rfl⟩)
      · exact hh
      exact ht _
    intro hy
    obtain ⟨i,rfl⟩:=hr a hy
    obtain ⟨j,hj,he⟩:=repeatZ f hp i
    cases j with
    | zero=> left; exact he.symm
    | succ j=> exact Or.inr ⟨_,hj,he⟩

end Rope

namespace Fir
variable (g:Fir)
lemma streak {S} (hs:S∈g.V) (hh:g.up S=none) (m:Gem→Bool) (hm:m (S,0)=true) :
    ∃ l: List Gem, ((S,0)::l).Nodup ∧
       (∀ a,a∈(S,0)::l ↔ g.nest S a ∧ m a=true) ∧
       Stripe (Flare (march g true) m) (S,0) l (S,0) ∧
       Stripe (Flare (march g false) m) (S,0) l.reverse (S,0):= by
   have hr : g.nest S (S,0):=⟨⟨hs,Nat.zero_le _⟩,⟨0, Flight.node hs⟩⟩
   let v : Gem := (S,0)
   let p i j:=g.nest S i ∧ g.roll i=j
   obtain ⟨l,hl,he,h⟩:= Rope.cutpoint g.roll hr (fun a e=>g.rise hh e)
                     (fun a e=>g.orbit hh e) (g.whirl hs hh)
   have h1 : ∀ a b,p a b → march g true a b := by
      rintro a b ⟨e,rfl⟩; exact ⟨e.1,rfl,(g.forward e.1).1⟩
   have h2 : ∀ a b,march g true a b → march g false b a := by
      rintro a b ⟨e,rfl,h⟩; exact ⟨h,(g.forward e).2,e⟩
   have hh : Stripe (march g false) v l.reverse v :=
         h.both (fun a b q=>h2 a b (h1 a b q))
   have hg : Stripe (march g true) v l v:= h.every h1
   refine ⟨l.filter m,?_,fun i=>?_,stripes hg m hm,?_⟩
   · simpa [hm] using hl.filter m
   · have hz:= he i
     simp only [List.mem_cons,List.mem_filter]
     grind
   simpa using stripes hh m hm

end Fir
end ExactDerandomization.Swirl

end

section

namespace ExactDerandomization.Swirl
open Relay
namespace Shows
variable {p:Shows} {s:Arena} (u:p.Covers s)

namespace Covers
include u

lemma stayst {v:Dot} {i} (h:v∈s.trees.V) (hi:i ≤ s.trees.broad v) (b:Bool) :
    s.l.state s.cost s.b (s.tag (v,i) b):=u.adm _ ⟨h,hi⟩ b

lemma truekeep {x} (hi : x.2 < s.trees.broad x.1) (h:x.1∈s.trees.V) :
    (gear p.keep p.keepK).f s.l.x (s.q,s.tag x false)=true := by
    rw [gear_at]; simp [keep,ray,u.rate x.1 h,hi]
lemma falsekeep {x : Gem} (hi : x.2=s.trees.broad x.1) (h:x.1∈s.trees.V) :
    (gear p.keep p.keepK).f s.l.x (s.q,s.tag x false)=false := by
    rw [gear_at]; simp [keep,ray,u.rate x.1 h,hi]
omit u in
lemma stopkeep (x:Gem) :
    (gear p.keep p.keepK).f s.l.x (s.q,s.tag x true)=false := by
    rw [gear_at]; simp [keep]
lemma powered {b v w} (hv:v∈s.trees.V) (h:s.trees.up v=some w) (e) :
   s.l.state s.cost s.b (s.tag (promote s.trees b v w) e):= by
    obtain ⟨ha,hb,hc,hd⟩:=s.trees.pairU v hv h
    apply u.stayst ha
    change v.1 < s.trees.broad w at hc
    split <;> omega

set_option maxHeartbeats 2000000 in
lemma sought {v i} (h:v∈s.trees.V) (hi:i ≤ s.trees.broad v)
    (he:∀ w,s.trees.up v=some w → i ≤ w.1) (b:Bool) :
    s.acts (p.chase b) (s.tag (v,i) false) (counted s b v):= by
   induction hi using Nat.decreasingInduction with
   | self=>
     have hp : s.trees.up v=none:=by
        cases hw:s.trees.up v with
        | none=>rfl
        | some w=>
          exfalso
          exact not_lt.mpr (he _ hw) (s.trees.pairU _ h hw).2.1
     rw [counted,hp]; exact .stop (u.falsekeep rfl h) (u.stayst h le_rfl _)
   | of_succ i hi ih=>
     by_cases hv : ∃ w,s.trees.up v=some w ∧ w.1=i
     · obtain ⟨w,hw,rfl⟩:=hv
       rw [counted,hw]
       have hz:= u.know true v h w.1 hi
       have hk : s.touch true v w.1 = s.wait ((true,v.1,w.1):Panel) w.2 := by
          simp [Arena.touch,Fir.probe,Fir.riseQ,hw]
       rw [hk] at hz
       have hn:=u.powered (b:=b) h hw true
       have hy: s.acts (etch _ (upK b))
             (s.wait ((true,v.1,w.1):Panel) w.2)
             (s.tag (promote s.trees b v w) true) :=
          etches _ (upK b) (l:=s.l) (c:=s.cost) (b:=s.b) (d:=s.d) (q:=s.q)
             (i:=((true,v.1,w.1):Panel)) (w:=s.hand w.2) rfl hz.spots.2 hn
       have hp: s.acts (p.chase b) (s.tag (promote s.trees b v w) true)
                           (s.tag (promote s.trees b v w) true):=.stop
                            ((stopkeep (p := p) (s := s)) (promote s.trees b v w)) hn
       exact .more (u.truekeep hi h) (.seq hz hy) hp
     have hg:= u.know true v h i hi
     have hw:s.touch true v i=s.tag (v,i) false:= by
        cases e:s.trees.up v with
        | none=> simp [Arena.touch,Fir.probe,Fir.riseQ,e]
        | some w=>
          have hz : w.1≠i:=fun hf=>hv ⟨_,e,hf⟩
          simp [Arena.touch,Fir.probe,Fir.riseQ,e,hz]
     rw [hw] at hg
     have hk : ∀ w,s.trees.up v=some w → i+1 ≤ w.1:=by
        intro w hw
        have hs:= he _ hw
        have hz : w.1≠i:=fun hf=>hv ⟨_,hw,hf⟩
        omega
     have hz:= ih hk
     refine .more (u.truekeep hi h) (.seq hg ?_) hz
     exact etches _ (upK b) rfl hg.spots.2 hz.spots.1

lemma wished {v i} (h:v∈s.trees.V) (hi:i ≤ s.trees.broad v) (b:Bool):
    s.acts (p.rise b) (s.tag (v,i) false) (s.tag (rer s b v) false):= by
   have he0:= u.sought h (Nat.zero_le _) (i:=0) (fun _ _=>Nat.zero_le _) b
   apply Lot.Mane.seq (etches _ topK rfl (u.stayst h hi false) he0.spots.1)
   refine .seq he0 ?_
   have hu:=he0.spots.2
   cases he:s.trees.up v with
   | none=>
     simp only [counted,he] at hu ⊢
     simp only [rer,he]
     exact etches _ (p.summitK b) (by simp [summit,u.rate v h]) hu (u.stayst h (i:=if b then 0 else s.trees.broad v) (by split <;> omega) false)
   | some w=>
     simp only [counted,he] at hu ⊢
     simp only [rer,he]
     exact etches _ (p.summitK b) rfl hu (u.powered h he false)

lemma child {v i} (h:v∈s.trees.V) (hi:i < s.trees.broad v) (b:Bool):
    s.acts (p.seeD b) (s.tag (v,i) false) (s.tag (chosen s b v i) false):= by
   have hz:= u.know false v h i hi
   cases he:s.trees.kid v i with
   | none=>
     have hs:s.touch false v i=s.tag (v,i) false:=by simp [Arena.touch,Fir.probe,he]
     rw [hs] at hz
     refine .seq hz ?_
     rw [chosen,he]
     exact etches _ (p.dockK b) rfl hz.spots.2 (u.stayst h (by split <;> omega) _)
   | some w=>
     have hs:s.touch false v i=s.wait ((true,v.1,i):Panel) w.2:=by simp [Arena.touch,Fir.probe,he]
     rw [hs] at hz
     obtain ⟨ha,hb,hc⟩:=s.trees.pairK v h i he
     refine .seq hz ?_
     rw [chosen,he]
     exact etches _ (p.dockK b) (by simp only [dock,← hc,u.rate w ha,ite_true, if_true]) hz.spots.2
                            (u.stayst ha (by split <;> omega) _)

lemma forwardx {v} (h:s.trees.live v) :
   s.acts (p.step true) (s.tag v false) (s.tag (s.trees.roll v) false) := by
   rcases v with ⟨v,i⟩
   by_cases hi:i < s.trees.broad v
   · refine .yes (u.truekeep hi h.1) ?_
     rw [show s.trees.roll (v,i)=chosen s true v i from by
       cases hw:s.trees.kid v i <;> simp [Fir.roll,chosen,hi,hw]]
     exact u.child h.1 hi true
   have he : i=s.trees.broad v:=le_antisymm h.2 (by omega)
   refine .no (u.falsekeep he h.1) ?_
   rw [show s.trees.roll (v,i)=rer s true v from by
        cases hw:s.trees.up v <;> simp [Fir.roll,hi,rer,promote,hw]]
   exact u.wished h.1 h.2 true
lemma previousx {v} (h:s.trees.live v) :
   s.acts (p.step false) (s.tag v false) (s.tag (s.trees.fold v) false) := by
   rcases v with ⟨v,i⟩; cases i with
   | zero=>
     refine .no (by rw [gear_at]; simp [highp]) ?_
     rw [show s.trees.fold (v,0)=rer s false v from by
       cases hw:s.trees.up v <;> simp [Fir.fold,rer,promote,hw]]
     exact u.wished h.1 h.2 false
   | succ i=>
     have hs := u.child (i:=i) h.1 h.2 false
     refine .yes (by rw [gear_at]; simp [highp])
       (.seq (etches _ downgrades rfl (u.stayst h.1 h.2 false) hs.spots.1) ?_)
     rw [show s.trees.fold (v,i+1)=chosen s false v i from by
        cases hw:s.trees.kid v i <;> simp [Fir.fold,chosen,hw]]
     exact hs

lemma turnx (b:Bool) {x y} (h:s.trees.march b x y):
   s.acts (p.step b) (s.tag x false) (s.tag y false):=by
   obtain ⟨h,rfl,-⟩:=h; cases b
   · exact u.previousx h
   exact u.forwardx h

omit u in
lemma restNeon (x:Gem) : (gear p.repeatQ p.repeatK).f s.l.x (s.q,s.tag x false) =
                          !(p.check s x):=gear_at _ _ _ _ _ _
lemma flash (b:Bool) {x y} (h:Flare (s.trees.march b) (p.check s) x y):
    s.acts (p.away b) (s.tag x false) (s.tag y false):= by
   induction h with
   | @arrive x y h e=>
     have hy:=u.turnx b h
     exact .seq hy (.stop (by rw [(restNeon (p := p) (s := s)),e]; rfl) hy.spots.2)
   | @climb x v z h e hz ih=>
     unfold away at ih
     cases ih with
     | seq hp hq=>
       exact .seq (u.turnx b h) (.more (by rw [(restNeon (p := p) (s := s)),e]; rfl) hp hq)

end Covers
end Shows
end ExactDerandomization.Swirl

end

section

/-! Cap from bounded tours; constants are continuation tags, not
additional allocations. -/
namespace ExactDerandomization.Swirl
open Relay

lemma Stripe.twain {α} {r s:α→α→Prop} {x l y} (h:Stripe r x l y) (e:Stripe s y l.reverse x):
    Stripe (fun a b=> r a b ∧ s b a) x l y := by
   have he : Stripe (fun a b=>s b a) x l y := by simpa using e.both (w:=fun a b=>s b a) (fun _ _ h=>h)
   clear e
   induction h with
   | run h=> cases he with | run e=> exact .run ⟨h,e⟩
   | hook h _ ih=> cases he with | hook v e=> exact .hook ⟨h,v⟩ (ih e)

namespace Rake
variable (r:Rake)

lemma Alley.ofStripe {r s a x l} (h:Stripe (r.pass s) x l a)
    (hs:r.root s a=true) (ht:r.root s x=false) (he:∀ i∈l,r.root s i=false):
    Alley r s a x (l.length+1):= by
    induction h with
    | run h=> exact .walk h ht (.home hs)
    | hook h e ih=> exact .walk h ht (ih hs (he _ (by simp)) fun i hi=>he i (by simp [hi]))
lemma sounded {s a b j} (h:Alley r s b a j) (n:ℕ) (y:ℕ → Cog) (w:Cog) {u}
    (hy:j≤n→ s.acts (y j) (s.tag b false) u)
    (hw:n<j→ s.acts w (s.tag a false) u) :
    s.acts (seek r n y w) (s.tag a false) u:= by
    induction h generalizing n y w with
    | home h=>
      cases n <;> exact .yes h (hy (Nat.zero_le _))
    | @walk j a b h e g ih=>
      cases n with
      | zero=> exact .no e (hw (by omega))
      | succ n=>
        exact .no e (.seq h.1 (ih n _ _ (fun ht=> hy (by omega)) (fun hz=> .seq h.2 (hw (by omega)))))

lemma attained {s x l} (h:r.Circuit s x l) (k:ℕ) (f:ℕ → Cog) {u}
   (he:s.acts (f (min l.length k)) (s.tag x false) u):
    s.acts (gather r k f) (s.tag x false) u:= by
   obtain ⟨hr,hi,h1⟩:=h
   cases l with
   | nil=>
      cases hr with
      | run hr=>
        apply Lot.Mane.seq hr.1
        apply r.sounded (.home hi)
        · intro; simpa using he
        intro h; omega
   | cons a l=>
      cases hr with
      | hook hp h=>
        have hv:=Alley.ofStripe h hi (h1 a (by simp)) (fun a e=>h1 a (by simp [e]))
        apply Lot.Mane.seq hp.1
        apply r.sounded hv
        · intro h; simpa [h] using he
        intro h
        exact .seq hp.2 (by simpa [show k≤l.length+1 by omega] using he)

lemma follow {s:Arena} {f a b l} (p:Stripe
               (fun a b=>s.acts f (s.tag a false) (s.tag b false)) a l b) {w u}
   (h:s.acts w (s.tag b false) u) :
    s.acts (ply f (l.length+1) w) (s.tag a false) u:=by
   induction p with
   | run hz=>exact .seq hz h
   | hook hz e ih=>exact .seq hz (ih (by assumption))

lemma climbed {s x l} (h:r.Circuit s x l) (k:ℕ) (y:ℕ → Cog) (bad:Cog)
   {u a b i} (hs:l=a++i::b)
   (hy:l.length≤k → s.acts (y (a.length+1)) (s.tag x false) u)
   (hw:k< l.length → s.acts bad (s.tag i false) u) :
   s.acts (r.surf k y bad) (s.tag i false) u:= by
   subst l
   have hh:= h.round.sever
   have ht:= Alley.ofStripe hh.2 h.init (h.others i (by simp)) (fun x h1=>h.others x (by simp [h1]))
   apply r.sounded ht
   · intro hb
     apply r.attained h
     simp only [List.length_append,List.length_cons]
     split
     · next hl=>
       have h1: (a++i::b).length ≤ k:=by simp; omega
       have hp:=hy h1
       convert hp using 1
       all_goals try with_reducible_and_instances rfl
       have hz : min (a.length+(b.length+1)) (k+1)+1-(b.length+1)=a.length+1:= by omega
       rw [hz]
     · next hl=>
       have he:k < (a++i::b).length:=by simp; omega
       have hu:=follow (hh.2.both (w:=fun a b=>s.acts r.back (s.tag a false) (s.tag b false))
                                      (fun y z h=>h.2)) (hw he)
       simpa using hu
   intro hb; apply hw; simp; omega

lemma chose {s x l} (h:r.Circuit s x l) (k i:ℕ) (yes bad:Cog)
   {u} (hy: (l.length≤ k ∧ 0 < i ∧ i≤l.length) →
             ∃ a b v,l=a++v::b ∧ i=a.length+1 ∧
                               s.acts yes (s.tag v false) u)
   (hw: ¬ (l.length≤ k ∧ 0 < i ∧ i≤l.length) → s.acts bad (s.tag x false) u):
    s.acts (r.dune k i yes bad) (s.tag x false) u:= by
   apply r.attained h
   split
   · next ht=>
     obtain ⟨a,b,v,e,ht1,hp⟩:=hy (by omega)
     subst l; subst i
     exact follow (h.round.sever.1.every (fun y z h=>h.1)) hp
   · next ht=> exact hw (by omega)

end Rake
end ExactDerandomization.Swirl

end

section

namespace ExactDerandomization.Swirl
open Relay Finset

namespace Twig
noncomputable section
variable (p:Twig)

lemma probeU {x i y} : p.tree.probe true x i=some y ↔ p.goes x y ∧ y.1=i:= by
   unfold Fir.probe Fir.riseQ
   rw [ite_eq_left rfl]
   cases h:p.tree.up x with
   | none=>
      refine ⟨by simp,fun he=>?_⟩
      have hz : p.tree.up x=some y:=p.atU.2 he.1
      rw [h] at hz; contradiction
   | some w=>
      have hm:=p.atU.1 h
      constructor
      · rintro hp; split at hp
        · next he=> grind
        contradiction
      intro h
      obtain rfl:= p.aim hm h.1
      grind
lemma probeD {x i y} : p.tree.probe false y i=some x ↔ p.goes x y∧ x.1=i:=p.atD

end
end Twig

end ExactDerandomization.Swirl

end

section

namespace ExactDerandomization.Swirl
open Relay Finset
namespace Bud
variable (p:Bud) (s:Clay)

namespace Wall
variable {p s} (h:Wall p s)
include h

lemma alive {v i c e:ℕ} (hc:c∈s.cursor) :
    p.Hill s (v,c) (i,e) ↔ p.lit s true (v,i) c=some e:=by
   unfold Hill lit; simp only [invert,ite_true, if_true]
   by_cases hv:p.ready s v i=true
   · obtain ⟨ha,hb,h1,h2⟩:=h.scaled hv
     rw [ite_eq_left hv]
     cases hk:p.entry s v with
     | zero=>
       by_cases ht:p.nextx s v 0=i+1 <;> simp [hv,walled,ha,hb,hc,ht] ; grind
     | succ k=>
       cases k with
       | zero=> by_cases ht:p.nextx s v (s.echo v c)=i+1 <;>
                      simp [hv,walled,ha,hb,hc,ht] ; grind
       | succ k=>
         simp only [hv,walled,ha,hb,hc,true_and,and_self ]
         constructor
         · intro e; exact e.2
         intro e; exact ⟨(((h.kite hv (by omega)).2 c hc true).2 _ e).1,e⟩
   simp [hv]

lemma hover {v i c e:ℕ} (hc:c∈s.cursor) :
    p.Hill s (v,e) (i,c) ↔ p.lit s false (i,v) c=some e:=by
   unfold Hill lit; simp only [invert,Bool.false_eq_true,ite_false, if_false]
   by_cases hv:p.ready s v i=true
   · obtain ⟨ha,hb,h1,h2⟩:=h.scaled hv
     rw [ite_eq_left hv]
     cases hk:p.entry s v with
     | zero=>
       by_cases ht:p.nextx s v 0=i+1 <;> simp [hv,walled,ha,hb,hc,ht] ; grind
     | succ k=>
       cases k with
       | zero=> by_cases ht:p.nextx s v (s.echo v c)=i+1 <;>
                      simp [hv,walled,ha,hb,hc,ht] <;> grind
       | succ k=>
         simp only [hv,walled,ha,hb,hc,true_and,and_self ]
         constructor
         · intro e; exact (((h.kite hv (by omega)).2 _ e.1 true).2 _ e.2).2
         intro e; exact ((h.kite hv (by omega)).2 c hc false).2 _ e
   simp [hv]

lemma auth (b:Bool) {v c:ℕ} (hc:c∈s.cursor) (i:ℕ) :
   h.twig.tree.probe b (v,c) i = (p.lit s b (v,i) c).map (fun j=>(i,j)):=by
   have he(w:Dot): h.twig.tree.probe b (v,c) i=some w ↔
                (p.lit s b (v,i) c).map (fun j=>(i,j))=some w:=by
      rcases w with ⟨w,e⟩
      cases b
      · rw [h.twig.probeD]
        by_cases hk:w=i
        · subst w; change p.Hill s (i,e) (v,c) ∧ _ ↔ _; rw [h.hover hc]; simp
        simp [hk,Ne.symm hk]
      · rw [h.twig.probeU]
        by_cases hk:w=i
        · subst w; change p.Hill s (v,c) (i,e) ∧ _ ↔ _; rw [h.alive hc]; simp
        simp [hk,Ne.symm hk]
   generalize h1:h.twig.tree.probe b (v,c) i=w at *
   generalize h2:(p.lit s b (v,i) c).map (fun j=>(i,j))=z at *
   cases w with
   | none=> cases z with
            | none=>rfl
            | some a=> have := he a; simp_all
   | some a=>
     exact ((he a).1 rfl).symm

lemma dusk (b:Bool) {v c:ℕ} (hc:c∈s.cursor) (i:ℕ) :
    (arena h).touch b (v,c) i =
      match p.lit s b (v,i) c with
      | none=> bed s false v i c
      | some e=>bed s true v i e:=by
   unfold Arena.touch
   have he : (arena h).trees.probe b (v,c) i=(p.lit s b (v,i) c).map (fun j=>(i,j)) :=
       h.auth b hc i
   rw [he]
   cases p.lit s b (v,i) c <;> rfl

end Wall
end Bud
end ExactDerandomization.Swirl

end

section

namespace ExactDerandomization.Swirl
open Relay Finset
namespace Bud
variable (p:Bud)

namespace Wall
variable {s p} (h:Wall p s)

set_option maxHeartbeats 800000 in
lemma handle {v c} (hv:v∈s.raw) (hc:c∈s.cursor) {i} (hi:i<p.range0 s v)
   (b:Bool):
   (arena h).acts (p.tackle b) (bed s false v i c) ((arena h).touch b (v,c) i):= by
   let a:Panel:=(false,v,i)
   let z:= invert b a.2
   have ha:=h.size hv hc i hi.le false
   rw [h.dusk b hc]
   have hz : z.1=(invert b (v,i)).1∧ z.2=(invert b (v,i)).2:=⟨rfl,rfl⟩
   have hg : (gear (p.gate b) (p.allow.runs.comp (putK b))).f s.l.x (s.q,bed s false v i c)=
                               p.ready s z.1 z.2 := gear_at ..
   have hy : p.chk b s.l.x (s.q,a)=p.entry s z.1:=rfl
   have hm : (gear (fun x a=> decide (p.chk b x a=0)) ((p.chkK b).eq (Kn.fix 0))).f
             s.l.x (s.q, bed s false v i c)=decide (p.entry s z.1=0):=gear_at ..
   by_cases ht:p.ready s z.1 z.2=true
   · apply Lot.Mane.yes (hg.trans ht)
     have ht' := ht
     dsimp only [z,a] at ht'
     cases he:p.entry s z.1 with
     | zero=>
       apply Lot.Mane.yes (by rw [hm,he]; rfl)
       by_cases he0:p.nextx s z.1 0=z.2+1
       · have hu : p.lit s b (v,i) c=some c:=by
             unfold lit; simp only [ht',ite_true, if_true]
             change (match p.entry s z.1 with | 0=> _ | 1=>_ | _=>_)=_
             rw [he]; exact ite_eq_left he0
         rw [hu]
         refine etches _ _ ?_ ha (h.size hv hc i hi.le true)
         change p.printx b s.l.x ((s.q,a),0)=(true,v,i)
         dsimp only [printx]; rw [hy,he,ite_eq_left (by omega)]
         change (decide (p.nextx s z.1 0=z.2+1),v,i)=(true,v,i)
         simp [he0]
       · have hu : p.lit s b (v,i) c=none:=by
             unfold lit; simp only [ht',ite_true, if_true]
             change (match p.entry s z.1 with | 0=> _ | 1=>_ | _=>_)=_
             rw [he]; exact ite_eq_right he0
         rw [hu]
         refine etches _ _ ?_ ha ha
         change p.printx b s.l.x ((s.q,a),0)=(false,v,i)
         dsimp only [printx]; rw [hy,he,ite_eq_left (by omega)]
         change (decide (p.nextx s z.1 0=z.2+1),v,i)=(false,v,i); simp [he0]
     | succ n=>
       apply Lot.Mane.no (by rw [hm,he]; simp)
       have hd:=h.call ht (show p.entry s z.1≠0 by omega) b
       have hc1 : s.l.jump s.cost s.b s.d (bed s false v i c).1 (p.poke s b z.1 z.2):=by
          cases b <;> exact hd
       have hc2:p.script b s.l.x (s.q, (bed s false v i c).1)=p.poke s b z.1 z.2:=by
          unfold script; simp [bed,Pause]; rfl
       have hc3 (t w:ℕ) : p.heedx b s.l.x ((s.q,(bed s false v i c).1),(t,w)) =
                                  Pause (p.printx b s.l.x ((s.q,a),t)) w:=by simp [heedx,a,bed,Pause]
       cases n with
       | zero=>
         let t:=s.echo z.1 c
         have hh:= h.upright ht he c hc b
         by_cases hb:p.nextx s z.1 t=z.2+1
         · have hu:p.lit s b (v,i) c=some c:=by
             unfold lit; simp only [ht',ite_true, if_true]
             change (match p.entry s z.1 with | 0=>_ | 1=>_ | _=>_)=_
             rw [he]; exact ite_eq_left hb
           have hs:p.printx b s.l.x ((s.q,a),t)=(true,v,i):=by
              dsimp only [printx]; rw [hy,he,ite_eq_left (by omega)]
              change (decide (p.nextx s z.1 t=z.2+1),v,i)=(true,v,i); simp [hb]
           rw [hu]; exact .toss hc2 ((hc3 t (s.hand c)).trans (congrArg (fun n=>Pause n (s.hand c)) hs)) ha (h.size hv hc i hi.le true) hc1 hh
         have hu:p.lit s b (v,i) c=none:=by
             unfold lit; simp only [ht',ite_true, if_true]
             change (match p.entry s z.1 with | 0=>_ | 1=>_ | _=>_)=_
             rw [he]; exact ite_eq_right hb
         have hs:p.printx b s.l.x ((s.q,a),t)=(false,v,i):=by
              dsimp only [printx]; rw [hy,he,ite_eq_left (by omega)]
              change (decide (p.nextx s z.1 t=z.2+1),v,i)=(false,v,i); simp [hb]
         rw [hu]; exact .toss hc2 ((hc3 t (s.hand c)).trans (congrArg (fun n=>Pause n (s.hand c)) hs)) ha ha hc1 hh
       | succ n=>
         have hh2 : 2 ≤ p.entry s z.1:=by omega
         have hh:= (h.kite ht hh2).2 c hc b
         have hQ:p.lit s b (v,i) c=s.stream z.1 (p.code s z.1 z.2) b c:=by
             unfold lit; simp only [ht',ite_true, if_true]
             change (match p.entry s z.1 with | 0=>_ | 1=>_ | _=>_)=_
             rw [he]
             rfl
         have hh1:=hh.1; unfold motorout at hh1
         rw [hQ]
         cases he0:s.stream z.1 (p.code s z.1 z.2) b c with
         | none=>
           have hs:p.printx b s.l.x ((s.q,a),0)=(false,v,i):=by
              dsimp only [printx]; rw [hy,he,ite_eq_right (show ¬ n+1+1 ≤ 1 by omega)]
              rfl
           rw [he0] at hh1; exact .toss hc2 ((hc3 0 (s.hand c)).trans (congrArg (fun n=>Pause n (s.hand c)) hs)) ha ha hc1 hh1
         | some w=>
           have hs:p.printx b s.l.x ((s.q,a),1)=(true,v,i):=by
              dsimp only [printx]; rw [hy,he,ite_eq_right (show ¬ n+1+1 ≤ 1 by omega)]
              rfl
           rw [he0] at hh1
           exact .toss hc2 ((hc3 1 (s.hand w)).trans (congrArg (fun n=>Pause n (s.hand w)) hs)) ha (h.size hv (hh.2 _ he0).1 i hi.le true) hc1 hh1
   have hx : p.ready s z.1 z.2=false := by simp_all
   apply Lot.Mane.no (hg.trans hx)
   have hu:p.lit s b (v,i) c=none:=by unfold lit; apply ite_eq_right ht
   rw [hu]; exact .edit rfl ha ha

theorem yields : p.showall.Covers (arena h) := by
   refine ⟨fun _ _=>rfl,?_,?_⟩
   · rintro ⟨⟨v,c⟩,i⟩ ⟨hv,ht⟩ b
     obtain ⟨hv,hc⟩:= (walled _).1 hv
     exact h.size hv hc i ht b
   rintro b ⟨v,c⟩ h0 i hi
   obtain ⟨hv,hc⟩:= (walled _).1 h0
   exact h.handle hv hc hi b

end Wall
end Bud
end ExactDerandomization.Swirl

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_AllocationPrograms
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.Reed.Board.centeral _root_.OAI.ExactDerandomization.Reed.Board.numbers _root_.OAI.ExactDerandomization.Sub.decname
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Guarded allocation and finite instruction interfaces for recursive queries.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Mint
open Relay Swirl Counter Finset
namespace Mill
variable (p:Mill) (s:Fuel)

lemma purity {v i} (h:p.compo s v=0) :
    p.good0 s.l.x (view s v i)=true :=by unfold compo at h; simp [good0,axis,h]

end Mill
end ExactDerandomization.Mint

end

section

namespace ExactDerandomization.Mint
open Relay Swirl Finset
namespace Mill
variable (p:Mill) (s:Fuel)
lemma mem_of {x} (h:p.Reserve s) (he:lb x≤prize p s) : x∈(p.clay s).raw :=
   mem_range.2 ((below x).trans_le (by
      change (2:ℕ)^(lb x)≤ min _ (2^prize p s)
      rw [min_eq_right h]; exact Nat.pow_le_pow_right Nat.zero_lt_two he))

lemma bid {x y} (h:p.Reserve s) (he:fitting p s x y) (hh:p.good0 s.l.x (view s x y)=true):
   p.bud.ready (p.clay s) x y=true := by
    apply (approved _ _).2
    have hc {x y} (h:lb x≤lb y*p.A): x < caplen y^p.A :=
       (below x).trans_le (by unfold caplen; rw [← pow_mul]; exact Nat.pow_le_pow_right Nat.zero_lt_two h)
    exact ⟨⟨p.mem_of s h he.1,p.mem_of s h he.2.1,hc he.2.2.2,hc he.2.2.1⟩,hh⟩

lemma meets0 {v i x} (h:p.Reserve s) (he:fitting p s v i) (hh:p.compo s v=0)
    (hk:p.label s v i 0=i+1) (hx:x∈s.domain) : minted p s (v,x) (i,x):=
   ⟨(Bud.walled _).2 ⟨p.mem_of s h he.1,hx⟩,(Bud.walled _).2 ⟨p.mem_of s h he.2.1,hx⟩,
        p.bid s h he (p.purity s hh),by
          change (match p.compo s v with | 0=>_ | 1=>_ | _=>_)
          rw [hh]; exact ⟨hk,rfl⟩⟩
lemma meets1 {v i x} (h:p.Reserve s) (he:fitting p s v i) (hh:p.compo s v=1)
    (hk:p.label s v i (s.echo (p.slipk s v) x)=i+1) (hz:p.afoot s v)
    (hx:x∈s.domain) : minted p s (v,x) (i,x):=
   ⟨(Bud.walled _).2 ⟨p.mem_of s h he.1,hx⟩,(Bud.walled _).2 ⟨p.mem_of s h he.2.1,hx⟩,
        p.bid s h he ((bright p s hh).2 hz),by
          change (match p.compo s v with | 0=>_ | 1=>_ | _=>_)
          rw [hh]; exact ⟨hk,rfl⟩⟩
lemma meets2 {v i x y b} (h:p.Reserve s) (he:fitting p s v i) (hh:p.compo s v=2)
    (hz:b=p.wherep s v i) (hk:p.label s v i b=i+1) (hf:p.swift s v b)
    (hx:x∈s.domain) (hy:y∈s.domain) (hr:s.stream (p.slipk s v) b true x=some y) :
    minted p s (v,x) (i,y):=by
   subst b
   exact ⟨(Bud.walled _).2 ⟨p.mem_of s h he.1,hx⟩,(Bud.walled _).2 ⟨p.mem_of s h he.2.1,hy⟩,
        p.bid s h he ((abroad p s (by change 2 ≤ p.compo s v; omega)).2 ⟨hf,hk⟩),by
          change (match p.compo s v with | 0=>_ | 1=>_ | _=>_)
          rw [hh]; exact hr⟩

lemma cinder0 {v c} (h:p.compo s v=0) (hh:∀ i,p.label s v i 0=0) : p.mate s (v,c) := by
   rintro ⟨i,y⟩ ⟨-,hz,_,e⟩
   change (match p.compo s v with| 0=> _| 1=>_|_=>_) at e
   rw [h] at e; have hp:p.label s v i 0=i+1:= e.1; rw [hh] at hp; omega
lemma cinder1 {v c} (h:p.compo s v=1) (hh:∀ i,p.label s v i (s.echo (p.slipk s v) c)=0) :
   p.mate s (v,c) := by
   rintro ⟨i,y⟩ ⟨-,hz,_,e⟩
   change (match p.compo s v with| 0=> _| 1=>_|_=>_) at e
   rw [h] at e; have hp:p.label s v i (s.echo (p.slipk s v) c)=i+1:= e.1; rw [hh] at hp; omega
end Mill
end ExactDerandomization.Mint

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ContourPrograms
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Relay.instWireInt
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.Reed.Board.centeral _root_.OAI.ExactDerandomization.Reed.Board.numbers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Canonical contour queries and bounded path selection.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Sub
open Relay Mint Swirl Counter

namespace Quill
variable (u:Quill)
lemma leftP (a b:ℕ): lb a ≤ lb (enc (a,b)) :=lb_mono (cord_fine a _).2.1.le
lemma rightP (a b:ℕ): lb b ≤ lb (enc (a,b)) :=lb_mono (le_trans (by omega: b≤b+1) (cord_fine a _).1.le)

lemma cname_l (b p i s) :
    lb (cname b p i s) ≤2*(lb b+lb p+lb i)+lb s+6 ∧
       lb p ≤ lb (cname b p i s) ∧ lb s ≤ lb (cname b p i s):= by
   let v : ℕ:=enc ((i,s):ℕ×ℕ)
   let w : ℕ:=enc ((p,v):ℕ×ℕ)
   have hp: w=enc (p,i,s):=rfl
   have hz: cname b p i s=enc (b,w):=rfl
   rw [hz]
   have he : lb w≤2*lb p+lb v+2:=measure_pair _ _
   have hs : lb v≤2*lb i+lb s+2:=measure_pair _ _
   have ht : lb (enc (b,w)) ≤ 2*lb b+lb w+2:=measure_pair _ _
   have hy : lb p≤lb w:=leftP p v
   have hy2:=rightP b w; have hy3 : lb v≤lb w:=rightP p v; have hy4 : lb s≤lb v:=rightP i s
   omega

lemma inProgG {k : ℕ} {label S} (h:u.Tidy)
    (hv: u.H≤ lb label) (he: lb label ≤ u.k*(u.H+1)) (ht:k≤ lb S) (hs:lb S ≤ 1+4*u.k*k) :
   u.Cush (going label S) (u.H+k+1) :=by
   have hp:=h.gain
   obtain ⟨h1,h2,h3⟩:=cname_l 2 label 0 S
   have hc : lb 2=2:=rfl
   rw [hc,lb_zero] at h1
   change _ ≤ _ at ht
   unfold Cush going; constructor
   · nlinarith
   have hz:=lb_pos (cname 2 label 0 S)
   omega

lemma capDone {z} (h:u.Tidy) (hv:u.H≤lb z) (he:lb z≤u.k*(u.H+1)):
    u.Cush (done z) (u.H+1):= by
   obtain ⟨h1,h2,h3⟩:=cname_l 3 z 0 0
   have hu : lb 3=2:=rfl
   rw [lb_zero,hu] at h1; have hp:=h.gain
   unfold Cush done; constructor
   · nlinarith
   have hz:=lb_pos (cname 3 z 0 0); omega
lemma capPrime {p} (h:u.Tidy) (he:lb p≤u.k):u.Cush (prime p) 1:= by
   obtain ⟨h1,h2,h3⟩:=cname_l 0 p 0 0
   rw [lb_zero] at h1
   have hp:=h.gain; unfold Cush prime
   have hz:=lb_pos (cname 0 p 0 0); omega
lemma capTell {p i s} (h:u.Tidy) (he:lb p≤u.k)
    (hy:i+1≤lb s)(hz:lb s ≤1+3*u.k*i):u.Cush (tell p i s) (i+1):= by
   obtain ⟨h1,h2,h3⟩:=cname_l 1 p i s
   rw [lb_one] at h1
   have hp:=h.gain
   have hh:=lb_le_inc i
   unfold Cush tell; constructor
   · nlinarith
   omega

lemma prepaid {v i} (h:u.Tidy) (e:u.Cush v i) (he:i≤u.H+u.B.w+1):
    lb v≤Mill.prize u.p u.s := by
   have hw : 1≤u.B.w:=h.run.wp
   have hh:= h.early; have hz:=h.gain; have ht:=h.reach
   obtain ⟨he1,he2⟩:=e
   have h1 : i≤u.B.t+ (u.k+2)*u.B.w :=by nlinarith
   change lb v ≤ charge u.A u.B.w u.B.t
   have h2 : 20*u.k*(u.k+2) ≤ u.A*u.A:=by
      have hz : 10*u.k ≤ u.A:=by nlinarith
      nlinarith [Nat.mul_le_mul hz hz]
   have h3 : 20*u.k≤ u.A:=by nlinarith
   unfold charge
   nlinarith [Nat.mul_le_mul_right u.B.w h2,Nat.mul_le_mul_right u.B.t h3,Nat.mul_le_mul_left (20*u.k) h1]

lemma team0 {v i w j} (h:u.Tidy) (hv:u.Cush v i) (hw:u.Cush w j) (he:i≤4*j) :
   lb v≤lb w*u.A:= by
   have ha:=h.gain; have he1:=h.reach
   have h2:i≤16*lb w:=by have hp:=hw.2; omega
   have h3:20*u.k*16 ≤ u.A:=by nlinarith
   have hz:=hv.1
   nlinarith [Nat.mul_le_mul_right (lb w) h3,Nat.mul_le_mul_left (20*u.k) h2]
lemma team {v i w j} (h:u.Tidy) (hv:u.Cush v i) (hw:u.Cush w j) (hi:i≤u.H+u.B.w+1)
    (hj:j≤u.H+u.B.w+1)(he:i≤4*j) (hf:j≤4*i):
    Mill.fitting u.p u.s v w := ⟨u.prepaid h hv hi,u.prepaid h hw hj,u.team0 h hv hw he,u.team0 h hw hv hf⟩

lemma structure_pay {v i f} (h:u.Tidy) (hv:u.Cush v i)
    (he:i≤u.H+(u.B.w-u.v.depth.f u.x0 f)+1)
    (ht:u.v.depth.f u.x0 f+1 ≤ u.B.w) (hh:u.v.clock.f u.x0 f=0) :
   Mill.faith u.p u.s v f := by
   let x:=u.B.w-u.v.depth.f u.x0 f; have hx:1≤x:=by dsimp only [x]; omega
   have hz:=h.gain; have hg:=h.reach
   change _+_≤_ ∧ span u.A x u.B.t (u.v.clock.f u.x0 f) (lb v+1)
   refine ⟨by change u.v.depth.f u.x0 f+u.v.D.f u.x0 u.q≤_; rw [h.gap0]; exact ht,?_⟩
   rw [hh]
   have hp:=hv.1
   have h1:i≤u.B.t+(u.k+2)*x:=by have hh1:=h.early; change i≤u.H+x+1 at he; nlinarith
   have h2:20*u.k≤u.A:=by nlinarith
   have h3:20*u.k*(u.k+2)+1≤u.A*u.A:=by nlinarith
   unfold span; nlinarith [Nat.mul_le_mul_right u.B.t h2,Nat.mul_le_mul_right x h3,Nat.mul_le_mul_left (20*u.k) h1]

lemma score_pay {v i f}(h:u.Tidy)(hv:u.Cush v (i+1))
   (he:i+u.v.clock.f u.x0 f≤ u.B.t+u.k) (hs:u.v.depth.f u.x0 f+1≤u.B.w):
    Mill.faith u.p u.s v f := by
   let x:=u.B.w-u.v.depth.f u.x0 f; have hx:1≤x:=by dsimp only [x]; omega
   have hp:=h.reach; have hg:=h.gain
   change _+_≤_ ∧ span u.A x u.B.t (u.v.clock.f u.x0 f) (lb v+1)
   refine ⟨by change u.v.depth.f u.x0 f+u.v.D.f u.x0 u.q≤_; rw [h.gap0]; exact hs,?_⟩
   have hz:=hv.1; have h1:20*u.k≤u.A:=by nlinarith
   have h2:u.k+2≤u.A:=by nlinarith
   have ht : u.A*(u.k+2) ≤ u.A*u.A*x := by
      have hm:u.A*(u.k+2) ≤ u.A*u.A:= Nat.mul_le_mul_left u.A h2
      nlinarith [Nat.mul_le_mul_left (u.A*u.A) hx]
   unfold span; nlinarith [Nat.mul_le_mul_left u.A he,Nat.mul_le_mul_right (i+1) h1]

end Quill
end ExactDerandomization.Sub

end

section

namespace ExactDerandomization.Sub
open Relay Mint Swirl Counter
namespace Quill
variable (u:Quill)

lemma Ax (b p i s j) : u.b.loom u.x0 (u.q,cname b p i s,j) = u.Aq b p i s j := by simp [Aq,Bow.loom]
lemma deco (b p i s):
    u.p.compo u.s (cname b p i s)= (u.Aq b p i s 0).1 :=
        congrArg (fun x=>x.1) (u.Ax b p i s 0)
lemma tripk (b p i s) : u.p.slipk u.s (cname b p i s)=(u.Aq b p i s 0).2.1 :=
    congrArg (fun x=>x.2.1) (u.Ax b p i s 0)
lemma stable (b p i s t v) : u.p.label u.s (cname b p i s) v t=(u.Aq b p i s t).2.2 :=
    congrArg (fun x=>x.2.2) (u.Ax b p i s t)

lemma chain_next (p c i) : u.chainR p c (i+1)=cord (u.s.echo (u.garnish p i) c) (u.chainR p c i):=rfl

lemma chain_size {p c} (h:u.Tidy)(e:u.Gown p c){i}(hi:i≤u.H) :
   i+1 ≤ lb (u.chainR p c i) ∧ lb (u.chainR p c i) ≤1+3*u.k*i ∧ 1≤u.chainR p c i:= by
    induction i with
    | zero=>change 0+1≤lb 1 ∧ lb 1≤_ ∧ 1≤1; rw [lb_one]; omega
    | succ i ih=>
      rw [u.chain_next]; obtain ⟨ha,hb,hc⟩:=ih (by omega)
      have hz:=lb_cord (u.s.echo (u.garnish p i) c) _ hc
      rw [hz]
      have hw:= lb_pos (u.s.echo (u.garnish p i) c)
      have hk:= e.lens i hi
      have hf:= h.gain
      refine ⟨by omega,by nlinarith,(cord_fine ..).2.2.le⟩

lemma pointing {p c i} (h:u.Tidy)(e:u.Gown p c) (hi:i≤u.H):
   u.Cush (tell p i (u.chainR p c i)) (i+1) :=
    let hk:= u.chain_size h e hi
    u.capTell h e.lengthp hk.1 hk.2.1

lemma prepared {p c}(h:u.Tidy) (g:u.Gown p c)(he:c∈u.s.domain):
    u.Track (prime p,c) (tell p u.H (u.chainR p c u.H),c):=by
   have e0: u.Cr (prime p,c) (tell p 0 1,c):=by
      have hk0 := u.pointing h g (Nat.zero_le _)
      change u.Cush (tell p 0 1) (0+1) at hk0
      apply u.p.meets0 u.s h.reserve
          (u.team h (u.capPrime h g.lengthp) hk0 (by omega) (by omega) (by omega) (by omega)) _ _ he
      · rw [u.deco]; rfl
      rw [u.stable]; simp [Aq,Bow.air,g.known,Bow.purec]
   suffices h:∀ i≤ u.H,u.Track (prime p,c) (tell p i (u.chainR p c i),c) by exact h _ le_rfl
   intro i hi
   induction i with
   | zero=> exact Relation.ReflTransGen.single e0
   | succ i ih=>
     apply Relation.ReflTransGen.tail (ih (by omega))
     have hz:=u.pointing h g (show i≤u.H by omega); let w:=tell p i (u.chainR p c i)
     have hi': i < u.b.steps.f u.x0 u.q:=hi
     have hp0:u.p.slipk u.s w=u.garnish p i:=by unfold w; rw [u.tripk]; simp [Aq,Bow.air,hi',garnish]
     apply u.p.meets1 u.s h.reserve (u.team h hz (u.pointing h g hi) (by omega) (by omega) (by omega) (by omega)) _ _ _ he
     · rw [u.deco]; simp [Aq,Bow.air,hi']
     · have hx:=hp0; unfold w at hx
       rw [hx,u.stable]
       simp [Aq,Bow.air,hi',u.chain_next]
     · obtain ⟨ha,hb,hc⟩:= g.law0 i hi
       change u.p.afoot u.s w
       unfold Mill.afoot; rw [hp0]
       exact ⟨hc,u.score_pay h hz ha hb⟩

lemma shut {p c} : u.p.mate u.s (done p,c) := by
   apply u.p.cinder0
   · rw [u.deco]; rfl
   intro i; rw [u.stable]; rfl
lemma different {a b c} : going a b≠done c:= by
   intro he
   have hc:= congrArg (fun x=> (dec x:Card).1) he
   simp [going,done] at hc

end Quill
end ExactDerandomization.Sub

end

section

namespace ExactDerandomization.Sub
open Relay Mint Swirl Counter
namespace Quill
variable (u:Quill)

lemma Herd.on {u:Quill} {a p c h e w} (hh:u.Herd a p c h e w) :
    u.Rating a p ∧ u.Bolts a p h e:=by cases hh with | solo h0 _=> exact ⟨h0.hr,h0.kin⟩ | pair hr _ _ _ _=>exact ⟨hr.hr,hr.kin⟩

lemma wagon_eq (l f) : wagon l f=Jet.tug (mesh l) f:= rfl

lemma coal {l a m p o f} (h:u.Tidy)(hx:u.Rating a p)(hh:u.Course l a m)
    (hv:u.little a f)(hz:u.Stringent o):
    u.Cush (cart o l f) (u.H+(m+u.grit a)+1) := by
   apply inProgG u h hz.1 hz.2
   · rw [wagon, measure_mesh]; have := hv.1; have := hh.room0; omega
   · rw [wagon, measure_mesh]; have := hv.2; have := hh.room1
     have he:=hx.positive; have hp:=h.gain
     nlinarith

lemma rag {l a m p} (hx:u.Rating a p)(hh:u.Course l a m) :
    u.H+(m+u.grit a)+1 ≤ u.H+u.B.w+1:=by
   have he:=hx.reach; have hz:=hh.dimensional; omega

lemma aloft {l a m} (hh:u.Course l a m):
    u.b.journey u.x0 (u.q,mesh l)=a:= by
   unfold Bow.journey
   exact exact_sweep (l:=l.reverse) hh.link (windback_mesh ..)

lemma goto {l a m p h t} {f:Jet} (ht:u.Tidy)(hp:u.Rating a p)
    (hz:u.Course l a m) (hy:u.Rating (u.lower a p h) t)
    (he:u.bulk (u.lower a p h)+u.grit a ≤ u.bulk a)
    (hi:u.little a f) (hh:Jet.rune f=h)(hk:Jet.port f=p):
    u.Course (enc f::l) (u.lower a p h) (m+u.grit a) := by
   obtain ⟨h1,h2,h3,h4⟩:=hz
   refine ⟨by omega,?_,?_,?_⟩
   · rw [measure_mesh]; have hz:=hi.1; omega
   · rw [measure_mesh]; have hz:=hi.2; have hg:=ht.gain; have hh:=hp.positive
     nlinarith
   rw [List.reverse_cons]
   exact Grid.Scan.snatch h4 (by
      simp [Bow.along,Bow.hint,hk,hh,lower,tagH]) hy.insured

lemma price1 {l a m p t} (hx:u.Rating a p)(hh:u.Course l a m) (hz:u.calm a t) :
   u.v.depth.f u.x0 t+1≤u.B.w ∧
       u.H+(m+u.grit a)+1 ≤ u.H+(u.B.w-u.v.depth.f u.x0 t)+1:= by
   have he:=hx.positive; have hv:=hh.dimensional; have ha:=hz.2; omega

lemma timeok {t l a m p f o} (h:u.Tidy)(hx:u.Rating a p)(he:u.Course l a m)
   (hy:u.little a f) (ho:u.Stringent o)
   (hh:u.calm a t): Mill.faith u.p u.s (cart o l f) t :=
     let hz:=u.price1 hx he hh
     u.structure_pay h (u.coal h hx he hy ho) hz.2 hz.1 hh.1

lemma ae {l o i f} :
    u.b.loom u.x0 (u.q,cart o l f,i) = u.b.inprog u.x0 (u.q,o,wagon l f,i):=
       u.Ax 2 o 0 (wagon l f) i

lemma resultv {l o i f m a} (he:u.Course l a m):
    u.b.loom u.x0 (u.q,cart o l f,i) =
   let t:=mesh l
   let v:=f
   let α:=a
   let _:=u.q
   let x:=u.x0
   let H:= Bow.hint α v
   let p:=u.b
   let work := fun z=> going o (Jet.tug t z)+1
   if Jet.band v=0 then (1,p.ask.f x (α,Jet.port v), if i=0 then 0 else work (Jet.jik v 1 i 0))
   else if Jet.band v=1 then (2,p.before.f x H,work (Jet.jik v 2 (Jet.rune v) i))
   else if Jet.band v=2 then
      if p.haskid.f x H then
         Bow.purec (going o (Jet.tug (Jet.tug t (Jet.turn v 3)) (p.readyJ x (p.other.f x H,p.passp.f x H)))+1)
      else Bow.purec (work (Jet.turn v 4))
   else if Jet.band v=4 then (2,p.knot.f x H,work (Jet.turn v 5))
   else if Jet.band v=5 then
         if t≤1 then Bow.purec (done o+1)
         else Bow.purec (going o (Jet.tug (aft t) (Jet.turn (Jet.cap t) 4))+1)
   else Bow.purec 0:=by
      rw [u.ae]; simp only [Bow.inprog,wagon_eq,Jet.cap_tug,Jet.aft_tug,u.aloft he]

end Quill
end ExactDerandomization.Sub

end

section

namespace ExactDerandomization.Sub
open Relay Mint Swirl Counter Relation
namespace Quill
variable (u:Quill)

lemma taking {l a m p o v w}(ht:u.Tidy)(hp:u.Rating a p)
    (hx:u.Course l a m)(hy:u.Stringent o) (hz:u.little a v)(hh:u.little a w):
    Mill.fitting u.p u.s (cart o l v) (cart o l w):=
   u.team ht (u.coal ht hp hx hz hy) (u.coal ht hp hx hh hy) (u.rag hp hx) (u.rag hp hx) (by omega) (by omega)

lemma ore0 {l a m} (hp:u.Course l a m) (o p i:ℕ):
    u.b.loom u.x0 (u.q,cart o l (u.fill a p),i)=
      (1,u.hear a p,if i=0 then 0 else future1 o l (u.kidJ a p i 0 1)):=by
   rw [u.resultv hp]; simp only [Jet.band,fill,Bow.readyJ,ite_true, if_true]; rfl
lemma ore1 {l a m} (hp:u.Course l a m) (o p h i:ℕ):
    u.b.loom u.x0 (u.q,cart o l (u.kidJ a p h 0 1),i)=
             (2,u.callB a p h, future1 o l (u.kidJ a p h i 2)):= by
   rw [u.resultv hp]; simp only [kidJ,Jet.band,Jet.jik,OfNat.one_ne_ofNat,one_ne_zero,ite_false, if_false,ite_true, if_true]; rfl
lemma ore4 {l a m} (hp:u.Course l a m) (o p h e i:ℕ):
    u.b.loom u.x0 (u.q,cart o l (u.kidJ a p h e 4),i)=
             (2,u.callP a p h, future1 o l (u.kidJ a p h e 5)):=by
   rw [u.resultv hp]; rfl

lemma pairTok2 (a p h e o:ℕ) (l:List ℕ) (v) :
   u.p.wherep u.s v (cart o l (u.kidJ a p h e 2)) = e:=by
   change Bow.peel0 u.x0 (_, _, cart ..) = _
   simp [Bow.peel0,Bow.peel, cart,going,wagon_eq,kidJ,Jet.jik,Jet.band,Jet.invp]
lemma pairTok5 (a p h e o:ℕ)(l:List ℕ) (v):
   u.p.wherep u.s v (cart o l (u.kidJ a p h e 5))=0:=by
   change Bow.peel0 u.x0 (_, _, cart ..) = _
   simp [Bow.peel0,Bow.peel,cart,going,wagon_eq,kidJ,Jet.jik,Jet.band]

lemma first0 {l a m p o c} (_:u.Tidy)(_:u.Rating a p)(hc:u.Course l a m)(_:u.Stringent o)
    (he:u.s.echo (u.hear a p) c=0):
    u.p.mate u.s (cart o l (u.fill a p),c):= by
   apply u.p.cinder1
   · exact congrArg Prod.fst (u.ore0 hc o p 0)
   intro i
   have hS: u.p.slipk u.s (cart o l (u.fill a p))=u.hear a p:=
      congrArg (fun x=> x.2.1) (u.ore0 hc o p 0)
   rw [hS,he]
   exact congrArg (fun x=>x.2.2) (u.ore0 hc o p 0)

lemma helm {l a m p o h e c z y w} (ht:u.Tidy)(hp:u.Chess a p h e c z y w)
    (hx:u.Course l a m)(ho:u.Stringent o):
    u.Cr (cart o l (u.fill a p),c) (cart o l (u.kidJ a p h 0 1),c):= by
   let v:=cart o l (u.fill a p)
   have h1:=u.ore0 hx o p
   have hs:u.p.slipk u.s v=u.hear a p:=congrArg (fun x=>x.2.1) (h1 0)
   change u.Cr (v,c) _
   apply u.p.meets1 u.s ht.reserve (u.taking ht hp.hr hx ho hp.hr.littleR hp.kin.before0) ?_ ?_ ?_ hp.hx
   · exact congrArg Prod.fst (h1 0)
   · rw [hs,hp.chosen]
     exact (congrArg (fun x=>x.2.2) (h1 h)).trans (ite_eq_right hp.extant)
   unfold Mill.afoot; rw [hs]
   exact ⟨hp.hr.get, u.timeok ht hp.hr hx hp.hr.littleR ho hp.hr.heat⟩

lemma swift0 {l a m p f o t r} (ht:u.Tidy)(hr:u.Rating a p)
    (hx:u.Course l a m) (hv:u.little a f) (ho:u.Stringent o)
    (he:u.p.slipk u.s (cart o l f)=t)(h:u.Orders a t r):
    u.p.swift u.s (cart o l f) r:=by
   unfold Mill.swift Mill.swept; rw [he]
   exact ⟨h.1,fun b=>u.timeok ht hr hx hv ho (h.2 b)⟩

lemma prowl {l a m p o h e c z y w} (ht:u.Tidy)(hp:u.Chess a p h e c z y w)
    (hx:u.Course l a m)(ho:u.Stringent o):
    u.Cr (cart o l (u.kidJ a p h 0 1),c) (cart o l (u.kidJ a p h e 2),z):=by
   let f:=u.kidJ a p h 0 1
   let v:=cart o l f; have hq:=u.ore1 hx o p h
   have hs:u.p.slipk u.s v=u.callB a p h:=congrArg (fun x=>x.2.1) (hq 0)
   change u.Cr (v,c) _
   apply u.p.meets2 u.s ht.reserve (u.taking ht hp.hr hx ho hp.kin.before0 (hp.kin.passed 2 (by omega)))
        (congrArg Prod.fst (hq 0)) (u.pairTok2 ..).symm (congrArg (fun x=>x.2.2) (hq e))
        (u.swift0 ht hp.hr hx hp.kin.before0 ho hs hp.kin.forward0) hp.hx hp.hz
   rw [hs]
   exact hp.peak

lemma shiver {l a m p o h e c z y w} (ht:u.Tidy)(hp:u.Chess a p h e c z y w)
    (hx:u.Course l a m)(ho:u.Stringent o):
    u.Cr (cart o l (u.kidJ a p h e 4),y) (cart o l (u.kidJ a p h e 5),w):=by
   let f:=u.kidJ a p h e 4; let v:=cart o l f; have hq:=u.ore4 hx o p h e
   have hs:u.p.slipk u.s v=u.callP a p h:=congrArg (fun x=>x.2.1) (hq 0)
   change u.Cr (v,y) _
   apply u.p.meets2 u.s ht.reserve
           (u.taking ht hp.hr hx ho (hp.kin.passed 4 (by omega)) (hp.kin.passed 5 (by omega)))
           (congrArg Prod.fst (hq 0)) (u.pairTok5 ..).symm (congrArg (fun x=>x.2.2) (hq 0))
           (u.swift0 ht hp.hr hx (hp.kin.passed 4 (by omega)) ho hs hp.kin.post) hp.hy hp.hw
   rw [hs]; exact hp.erode

end Quill
end ExactDerandomization.Sub

end

section

namespace ExactDerandomization.Sub
open Relay Mint Swirl Counter Relation
namespace Quill
variable (u:Quill)
lemma ore2 {l a m} (hp:u.Course l a m) (o p h e i:ℕ):
   u.b.loom u.x0 (u.q,cart o l (u.kidJ a p h e 2),i)=
      if u.dives a p h then
         Bow.purec (future1 o (nextJ u a p h e::l) (u.fill (u.lower a p h) (u.portD a p h)))
      else Bow.purec (future1 o l (u.kidJ a p h e 4)):= by
   rw [u.resultv hp]
   unfold kidJ Jet.band Jet.jik; rfl

lemma blink0 {v i z}(ht:u.Tidy)(h:u.b.loom u.x0 (u.q,v,0)=Bow.purec (i+1))
    (he:u.p.fitting u.s v i) (hh:z∈u.s.domain): u.Cr (v,z) (i,z) :=
   u.p.meets0 u.s ht.reserve he (congrArg Prod.fst h) (congrArg (fun x=>x.2.2) h) hh

lemma downfit {l S a m alpha p p' o v w}(ht:u.Tidy)(hp:u.Rating a p)
    (hx:u.Course l a m)(hy:u.Stringent o) (hz:u.little a v)
    (hr:u.Rating alpha p')(hk:u.Course S alpha (m+u.grit a))
    (hm:u.little alpha w) (hh:u.grit alpha ≤2*u.grit a):
    Mill.fitting u.p u.s (cart o l v) (cart o S w) :=
   u.team ht (u.coal ht hp hx hz hy) (u.coal ht hr hk hm hy) (u.rag hp hx) (u.rag hr hk)
           (by omega) (by omega)

lemma pop5 {l f a m} (hp:u.Course (enc f::l) a m)
   (o p h g i:ℕ): u.b.loom u.x0 (u.q,cart o (enc f::l) (u.kidJ a p h g 5),i)=
        Bow.purec (future1 o l (Jet.turn f 4)) := by
   rw [u.resultv hp]
   suffices he :
       (if mesh (enc f::l)≤1 then Bow.purec (done o+1)
         else Bow.purec (going o
               (Jet.tug (aft (mesh (enc f::l))) (Jet.turn (Jet.cap (mesh (enc f::l))) 4)) +1))
            = Bow.purec (future1 o l (Jet.turn f 4)) by
      convert he using 1
      all_goals try with_reducible_and_instances rfl
      rfl
   change (if Jet.tug (mesh l) f≤1 then _ else _)=_
   have he1 : ¬Jet.tug (mesh l) f≤1:=not_le_of_gt (cord_fine ..).2.2
   rw [ite_eq_right he1]
   change Bow.purec (going o (Jet.tug (aft (Jet.tug (mesh l) f)) (Jet.turn (Jet.cap (Jet.tug (mesh l) f)) 4))+1)=_
   rw [Jet.aft_tug,Jet.cap_tug]; rfl

lemma popped_only {a} (hp:u.Course [] a 0) (o p h g):
    u.b.loom u.x0 (u.q,cart o [] (u.kidJ a p h g 5),0)=Bow.purec (done o+1):=by rw [u.resultv hp]; rfl

lemma reverse_fit (p:Mill)(s:Mill.Fuel){v w}(h:p.fitting s v w):p.fitting s w v:=
   ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

lemma flagdown {l a m p h e o c z y w}(ht:u.Tidy)(hp:u.Chess a p h e c z y w)
    (hx:u.Course l a m) (ho:u.Stringent o) (hy:u.dives a p h=false):
   u.Cr (cart o l (u.kidJ a p h e 2),z) (cart o l (u.kidJ a p h e 4),z):=
    u.blink0 ht ((u.ore2 hx o p h e 0).trans (ite_eq_right (by simp [hy])))
           (u.taking ht hp.hr hx ho (hp.kin.passed 2 (by omega)) (hp.kin.passed 4 (by omega))) hp.hz

lemma ladder {a m p l o h e c w} (ht:u.Tidy) (hp:u.Herd a p c h e w)
   (hx:u.Course l a m) (ho:u.Stringent o):
   u.Track (cart o l (u.fill a p),c) (cart o l (u.kidJ a p h e 5),w) := by
   induction hp generalizing l m with
   | solo hr h1=>
      exact ReflTransGen.tail (.tail (.tail (.single (u.helm ht hr hx ho)) (u.prowl ht hr hx ho))
             (u.flagdown ht hr hx ho h1)) (u.shiver ht hr hx ho)
   | @pair a p h e c z y w f g hr hv hd hy he ih=>
      let S:= nextJ u a p h e :: l
      obtain ⟨hf,hh⟩:=he.on
      have hy' : u.Course S (u.lower a p h) (m+u.grit a) :=
        u.goto ht hr.hr hx hf hd (hr.kin.passed 3 (by omega)) rfl rfl
      have ht1:= ih hy'
      have hu0:= u.ore2 hx o p h e 0
      have hs:= u.downfit ht hr.hr hx ho (hr.kin.passed 2 (by omega)) hf hy' hf.littleR hy
      have hs2:= u.downfit ht hr.hr hx ho (hr.kin.passed 4 (by omega)) hf hy' (hh.passed 5 (by omega)) hy
      have hp1: u.Cr (cart o l (u.kidJ a p h e 2),z) (cart o S (u.fill (u.lower a p h) (u.portD a p h)),z):=
         u.blink0 ht (hu0.trans (ite_eq_left hv)) hs hr.hz
      have hp5:u.b.loom u.x0 (u.q,cart o S (u.kidJ (u.lower a p h) (u.portD a p h) f g 5),0)=
                        Bow.purec (future1 o l (u.kidJ a p h e 4)):=
         u.pop5 hy' o (u.portD a p h) f g 0
      have hpf := u.blink0 ht hp5 (reverse_fit _ _ hs2) hr.hy
      exact .tail (.tail ((ReflTransGen.tail (.tail (.single (u.helm ht hr hx ho))
                       (u.prowl ht hr hx ho)) hp1).trans ht1) hpf) (u.shiver ht hr hx ho)

lemma dawn {p}(ht:u.Tidy)(he:u.Rating u.child p):
     u.Course [] u.child 0:=⟨by simpa using ht.openR,Nat.zero_le _,by change lb 1≤_; rw [lb_one]; omega,
                             .nil he.insured⟩

lemma cool {p c}(ht:u.Tidy)(he:u.Gown p c)(hk:u.Rating u.child p)(hx:c∈u.s.domain):
    u.Track (prime p,c) (cart (u.scent p c) [] (u.fill u.child p),c) := by
   let hz:=u.prepared ht he hx
   apply ReflTransGen.tail hz
   have hv:=u.pointing ht he (i:=u.H) le_rfl
   have hs:=u.coal ht hk (u.dawn ht hk) hk.littleR he.hair
   have heF:u.b.loom u.x0 (u.q,tell p u.H (u.chainR p c u.H),0)= Bow.purec (cart (u.scent p c) [] (u.fill u.child p)+1):=by
      rw [u.Ax]; simp [Aq,Bow.air,H]
      rfl
   have hg := ht.steady; have hu:=ht.run.wp
   change 1 ≤ u.B.w at hu
   apply u.blink0 ht heF (u.team ht hv hs (by omega) (by omega) (by omega) (by omega)) hx

lemma onion {p c h e w} (ht:u.Tidy)(he:u.Gown p c)
    (hc:c∈u.s.domain) (hw:w∈u.s.domain)
    (hk:u.Herd u.child p c h e w):
    u.Track (prime p,c) (done (u.scent p c),w):= by
   obtain ⟨ha,hb⟩:=hk.on
   have hs:=u.dawn ht ha
   have hh:=u.ladder ht hk hs he.hair
   apply ReflTransGen.tail ((u.cool ht he ha hc).trans hh)
   let v:=u.coal ht ha hs (hb.passed 5 (by omega)) he.hair
   have he:=u.capDone ht he.hair.1 he.hair.2
   have hp:=ht.steady; have hr:=ht.run.wp
   change 1 ≤ u.B.w at hr
   exact u.blink0 ht (u.popped_only hs ..)
             (u.team ht v he (by omega) (by omega) (by omega) (by omega)) hw
end Quill
end ExactDerandomization.Sub

end

section

namespace ExactDerandomization.Sub
open Relay Mint Swirl Counter Relation Finset

lemma priority (p q): prime p≠done q:=by
   intro h; have e:=congrArg (fun x=>(dec x:Card).1) h; simp [prime,done] at e

namespace Quill
noncomputable section
variable (u:Quill)
lemma marked {h:u.Tidy} {p c} (he:p<u.b.ports.f u.x0 u.q):
   (snag u.p).p.check (u.hall h) (gem0 (prime p) c)=true ∧
    (snag u.p).root (u.hall h) (gem0 (prime p) c)=false := by
    constructor
    · change u.b.stripe0 u.x0 (u.q,prime p,0)=true
      simp [Bow.stripe0,priority,prime,he]
    rw [Rake.root,snag,gear_at]
    simp [helmet,prime]
lemma capped (h:u.Tidy) (o c:ℕ):
   (snag u.p).p.check (u.hall h) (gem0 (done o) c)=true ∧
   (snag u.p).root (u.hall h) (gem0 (done o) c)=true:=by
    constructor
    · change u.b.stripe0 u.x0 (u.q,done o,0)=true; simp [Bow.stripe0,done]
    rw [Rake.root,snag,gear_at]; simp [helmet,done]
lemma casing (h:u.Tidy){v: Gem}(he:(snag u.p).p.check (u.hall h) v=true):
    (∃ o c,v=gem0 (done o) c) ∨ ∃ p c,v=gem0 (prime p) c ∧ p<u.b.ports.f u.x0 u.q:=by
    rcases v with ⟨⟨v,c⟩,j⟩
    let o:=(dec v:Card).2.1
    change (if j=0 then if v=done o then true else if v=prime o then decide (o < u.b.ports.f u.x0 u.q)
          else false else false)=true at he
    split at he
    · next hw=>
       split at he
       · next hh=> exact Or.inl ⟨o,c,by unfold gem0; rw [hh,hw]⟩
       split at he
       · next hh=> exact Or.inr ⟨o,c,by unfold gem0; rw [hh,hw],of_decide_eq_true he⟩
       contradiction
    contradiction

lemma up_act (h:u.Tidy) {a b} : (u.upG h).up a=some b ↔ u.Cr a b :=
    (u.forge h).twig.atU
lemma blocked {h:u.Tidy} {a} (he:u.p.mate u.s a) : (u.upG h).up a=none := by
   cases hz:(u.upG h).up a with
   | none=> rfl
   | some b=> exact False.elim (he b ((u.up_act h).1 hz))

lemma domain_ok {h:u.Tidy} {x:Dot} (hh:x∈(u.upG h).V):x.2∈u.s.domain :=
   ((Bud.walled _).1 hh).2
lemma root_ok {h:u.Tidy}{o c} (ho:u.Stringent o)(hc:c∈u.s.domain):
   (done o,c)∈(u.upG h).V:= by
    apply (Bud.walled _).2
    exact ⟨u.p.mem_of u.s h.reserve (u.prepaid h (u.capDone h ho.1 ho.2) (by omega)),hc⟩

lemma together (h:u.Tidy){r a b} (hr:(u.upG h).up r=none) (ha:u.Track a b):
   u.Budded h r a ↔ u.Budded h r b:= by
   induction ha with
   | refl=>rfl
   | @tail a b hx e ih=>
     rw [ih]
     have he:= (u.up_act h).2 e
     constructor
     · rintro ⟨n,hn⟩
       cases hn with
       | node=> grind
       | above h hz hh=> rw [he] at hz; obtain rfl := Option.some.inj hz; exact ⟨_,hh⟩
     rintro ⟨n,hb⟩
     exact ⟨_,.above ((u.forge h).twig.pairs e).1 he hb⟩
lemma unite {h:u.Tidy}{r v:Dot}(he:u.Budded h r v)(hp:(u.upG h).up v=none):v=r:=by
    obtain ⟨n,hn⟩:=he
    cases hn <;> grind

lemma to_entry {h:u.Tidy}{o c a p s} (ho:u.Stringent o)(hc:c∈u.s.domain)(ha:a∈u.s.domain)
    (he:u.Lane u.child p a s)(hr:u.Gown p a):
    u.Budded h (done o,c) (prime p,a) ↔ s=some c ∧ o=u.scent p a:= by
    have hu:(u.upG h).up (done o,c)=none:=u.blocked (u.shut)
    cases he with
    | dry hx hk hw=>
       rw [u.together h hu (u.cool h hr hx ha)]
       refine ⟨fun h0=>?_,by simp⟩
       have hv:=u.first0 h hx (u.dawn h hx) hr.hair hw
       have h1:=u.unite h0 (u.blocked hv)
       have h2:=congrArg Prod.fst h1
       exact False.elim (different h2)
    | born hw=>
       rename_i i j b
       have he:b∈u.s.domain:=by
          cases hw with
          | solo hr _=> exact hr.hw
          | pair hr _ _ _ _=> exact hr.hw
       rw [u.together h hu (u.onion h hr ha he hw)]
       constructor
       · intro hv
         have h1:=u.unite hv (u.blocked u.shut)
         have hg : done (u.scent p a)=done o:=congrArg Prod.fst h1
         have hg2:=congrArg (fun x=>(dec x:Card).2.1) hg
         simp only [done,decname] at hg2
         exact ⟨congrArg some (congrArg Prod.snd h1),hg2.symm⟩
       rintro ⟨e,h1⟩; obtain rfl:=Option.some.inj e; rw [← h1]
       exact ⟨0,.node (u.root_ok ho hc)⟩

lemma arrival {h:u.Tidy} {o c f y} (hs:u.Suite f)(ho:u.Stringent o)(hc:c∈u.s.domain):
    u.ent f o c y ↔
     (u.upG h).nest (done o,c) y ∧
       (snag u.p).p.check (u.hall h) y=true ∧ y ≠ gem0 (done o) c:= by
    constructor
    · rintro ⟨a,ha,i,hi,rfl,e,hx⟩
      obtain ⟨hl,hw⟩:= hs.row a ha i hi
      obtain ⟨n,hk⟩:= (u.to_entry ho hc ha hl hw).2 ⟨e,hx⟩
      exact ⟨⟨⟨hk.on,Nat.zero_le _⟩,_,hk⟩,(u.marked hi).1,fun e=>priority i o
                                                           (congrArg (fun x=>x.1.1) e)⟩
    rintro ⟨hv,hx,hz⟩
    rcases u.casing h hx with ⟨v,w,rfl⟩ | ⟨p,a,rfl,hp⟩
    · exact False.elim (hz (congrArg (fun x:Dot=>(x,0)) (u.unite hv.2 (u.blocked u.shut))))
    have he:a∈u.s.domain:=u.domain_ok hv.1.1
    obtain ⟨hr,ht⟩:=hs.row a he p hp
    exact ⟨a,he,p,hp,rfl,(u.to_entry ho hc he hr ht).1 hv.2⟩

lemma beat (h:u.Tidy){f o c}(hp:u.Suite f)(ho:u.Stringent o)(hc:c∈u.s.domain) :
   ∃ l,u.Wheel h f o c l:= by
    obtain ⟨l,hl,hz,h1,h2⟩:= (u.upG h).streak (u.root_ok ho hc) (u.blocked u.shut)
                                           ((snag u.p).p.check (u.hall h)) (u.capped h o c).1
    refine ⟨l,h1,h2,(List.nodup_cons.1 hl).2,fun y=>?_⟩
    rw [u.arrival (h:=h) hp ho hc]
    have hg:= (List.nodup_cons.1 hl).1
    have hh:=hz y
    unfold gem0
    rw [List.mem_cons] at hh
    grind

lemma drum {h:u.Tidy}{f o c l}(hv:u.Wheel h f o c l):
    (snag u.p).Circuit (u.hall h) (gem0 (done o) c) l:= by
    have hg : (snag u.p).p.Covers (u.hall h):=(u.forge h).yields
    refine ⟨(hv.front.twain hv.aft).every (fun a b ⟨e,g⟩=>⟨hg.flash _ e,hg.flash _ g⟩),
                        (u.capped h o c).2,?_⟩
    intro v hx
    obtain ⟨a,_,p,ht,rfl,_,_⟩:= (hv.members v).1 hx
    exact (u.marked ht).2

lemma past {h:u.Tidy} {f o c l} (hs:u.Wheel h f o c l)
    {w} (h1:(u.gloved w).Tidy):
    (u.gloved w).Wheel h1 f o c l:=by
    rcases hs with ⟨ha,hb,hc,hd⟩

    exact ⟨ha,hb,hc,hd⟩

end
end Quill
end ExactDerandomization.Sub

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
-- module Solutions.OAIQ527.Logspace_BoundedTours
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.Reed.Board.centeral _root_.OAI.ExactDerandomization.Reed.Board.numbers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Bounded tours, paired path operations, and finite traversal programs.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Plaza
open Relay Mint Swirl Counter Relation Finset _root_.OAI.ExactDerandomization.Sub

lemma pledge_eq {a b c d}: pledge a b=pledge c d ↔ a=c ∧ b=d:=by
    refine ⟨fun e=> ?_,by rintro ⟨rfl,rfl⟩; rfl⟩
    have hp : Sub.prime b=Sub.prime d := congrArg (fun x=>x.1.1) e
    have he:=congrArg (fun n=> (dec n:Sub.Card).2.1) hp
    simp [Sub.prime] at he
    exact ⟨congrArg (fun x=>x.1.2) e,he⟩

namespace Deck
variable (p:Deck)
lemma rimmem {xs x r}(h:rim xs x r):x∈xs∧ 0 < r∧ r≤xs.length:=by
    obtain ⟨a,b,rfl,rfl⟩:=h; simp
lemma splitup {xs:List Gem} {r:ℕ} (h:0 < r)(hv:r≤xs.length):
    ∃ x,rim xs x r:=by
    induction xs generalizing r with
    | nil=> simp_all
    | cons y l ih=>
      by_cases hz:r=1
      · exact ⟨y,[],l,rfl,hz⟩
      obtain ⟨z,a,b,ha,hb⟩:= ih (r:=r-1) (by omega) (by simp at hv; omega)
      exact ⟨z,y::a,b,by simp [ha],by simp; omega⟩
lemma uniq1 {l x y r} (h:rim l x r)(e:rim l y r) : x=y:=by
    obtain ⟨a,b,rfl,h1⟩:=h; obtain ⟨c,d,h,h2⟩:=e
    have he:c.length=a.length:=by omega
    have hf:= congrArg (fun l=>l[a.length]?) h
    simp [he] at hf
    exact hf
lemma uniq2 {l x r t}(h:rim l x r)(e:rim l x t) (hp:l.Nodup): r=t := by
    obtain ⟨a,b,rfl,rfl⟩:=h; obtain ⟨c,d,h2,rfl⟩:=e
    have he1 : x∉a:=fun h=> List.disjoint_left.1 ((List.nodup_append'.1 hp).2.2) h (by simp)
    rw [h2] at hp
    have he2 : x∉c:=fun h=> List.disjoint_left.1 ((List.nodup_append'.1 hp).2.2) h (by simp)
    have hq:=congrArg (fun l=>l.idxOf x) h2
    simp [List.idxOf_append,he1,he2] at hq
    rw [hq]

namespace Licence
variable {p : Deck} {h:p.u.Tidy} (s:p.Licence h)
include s
lemma scented (z w:ℕ): p.u.scent z w=sealG p.u:=by
    unfold Quill.scent; rw [s.began]; rfl

lemma trace0 {y c}(hc:c∈p.dom):y∈p.trace c ↔ ∃ a∈p.dom,∃ i < p.slots,y=pledge a i ∧ p.f a i=some c:=by
    rw [(s.wheels _ hc).members]; constructor
    · rintro ⟨a,b,c,d,e,f,h⟩; exact ⟨a,b,c,d,e,f⟩
    rintro ⟨a,ha,i,hv,hk,hh⟩; exact ⟨a,ha,i,hv,hk,hh,(s.scented ..).symm⟩

lemma traceL {i a b}(he:b∈p.dom):pledge a i∈p.trace b ↔ a∈p.dom ∧ i < p.slots ∧ p.f a i=some b:=by
    rw [s.trace0 he]
    simp [pledge_eq]

lemma entry {k i r a b}(hz:p.takes k i r a b):p.f a i=some b:=
    ((s.traceL hz.1).1 (rimmem hz.2.2).1).2.2
lemma agree {k i r t a b c}(h1:p.takes k i r a b)(h2:p.takes k i t a c):
    b=c∧r=t:=by
    obtain rfl:= Option.some.inj ((s.entry h1).symm.trans (s.entry h2))
    exact ⟨rfl,uniq2 h1.2.2 h2.2.2 (s.wheels _ h2.1).unique⟩

end Licence

lemma back0 {k i r j a b c}(h1:p.takes k i r a b)(h2:p.takes k j r c b) : a=c∧ i=j:=
       pledge_eq.1 (uniq1 h1.2.2 h2.2.2)

end Deck
end ExactDerandomization.Plaza

end

section

namespace ExactDerandomization.Plaza
open Relay Swirl Mint _root_.OAI.ExactDerandomization.Sub Counter

namespace Deck
variable (p:Deck)
noncomputable section

lemma bitAdm {a} (h:p.u.Tidy) (ha:a∈p.dom) {k:ℕ} (hk:k≤1):
    p.now h (p.at0 k a):= by
    let b:=p.u.B
    have hv:1≤b.w:=h.run.wp
    let c:=p.u.p.price
    have he:1≤p.u.A:=h.run.ax
    have hc:4 ≤ c:=by change 4≤ p.u.A*(2*p.u.A+40); nlinarith
    refine ⟨h.run.hands _ ha,?_⟩
    change span c b.w b.t 0 (lb k+1)
    have hu:= lb_mono hk; rw [lb_one] at hu
    unfold span; nlinarith [Nat.mul_le_mul_left (c*c) hv]

lemma trackAll {a i}(h:p.u.Tidy) (s:p.Licence h) (ha:a∈p.dom) (hi:i<p.slots):
    p.u.Rating p.u.child i ∧
    p.now h (p.angi h (Sub.prime i) a) ∧
    (p.u.s.echo (p.u.hear p.u.child i) a=0 ↔ p.f a i=none) ∧
          ∀ b,p.f a i=some b → b∈p.dom:= by
    obtain ⟨hp,hz⟩:= s.suit0.row a ha i hi
    have he:p.now h (p.angi h (Sub.prime i) a):=by
       apply ((p.u.forge h).yields).adm (v:=pledge a i)
       refine ⟨?_,Nat.zero_le _⟩
       apply (Bud.walled _).2
       exact ⟨p.u.p.mem_of p.u.s h.reserve (p.u.prepaid h (p.u.capPrime h hz.lengthp) (by omega)),ha⟩
    cases hf: p.f a i with
    | none=>
      rw [hf] at hp
      cases hp with | dry hr _ hl=> exact ⟨hr,he,by simp [hl],by simp⟩
    | some y=>
      rw [hf] at hp
      cases hp with | born hh=>
       cases hh with
       | solo h0 hz=>
         refine ⟨h0.hr,he,by rw [h0.chosen]; simp [h0.extant],?_⟩
         intro b he; obtain rfl:=Option.some.inj he; exact h0.hw
       | pair h0 ht g y hw=>
         refine ⟨h0.hr,he,by rw [h0.chosen]; simp [h0.extant],?_⟩
         intro b he; obtain rfl:=Option.some.inj he; exact h0.hw

lemma march {k c i}(h:p.u.Tidy)(hl:c∈p.dom)(hv:p.u.Rating p.u.child i)
    (hk:k=(if p.u.s.echo (p.u.hear p.u.child i) c=0 then 0 else 1)):
    p.net h (screen p.u.b i) (p.at0 0 c) (p.at0 k c):= by
    let u:=p.u; let f:=u.hear u.child i; let a:=u.A
    have hr:=hv.heat.1; have hw: u.v.depth.f u.x0 f+1 ≤ u.B.w:=by
       have hp:=hv.heat.2; rw [h.steady] at hp
       exact hp.trans h.openR
    have he : Mill.faith u.p u.s 0 f:=by
       have ha: 1 ≤ a:=h.run.ax
       have hA : 4 ≤ a:=by
         have hs:=h.gain; have hv:=h.reach
         change 4≤p.u.A; nlinarith
       change _+_ ≤ u.B.w ∧ span a (u.B.w-u.v.depth.f u.x0 f) _ (u.v.clock.f u.x0 f) _
       have hp : 1 ≤ u.B.w-u.v.depth.f u.x0 f :=by omega
       constructor
       · convert hw using 1
         all_goals try with_reducible_and_instances rfl
         change _+p.u.v.D.f p.u.x0 p.u.q=(_+1)
         rw [h.gap0]
         rfl
       · rw [show u.v.clock.f u.x0 f=0 from hr,lb_zero]; unfold span
         nlinarith [Nat.mul_le_mul_left (a*a) hp]
    have hu:= h.run.ring f hv.get ⟨_,he⟩ c hl
    refine .toss (q':=f) ?_ ?_ (p.bitAdm h hl (by omega)) (p.bitAdm h hl (by split at hk <;> omega))
                     ?_ hu
    · rfl
    · subst k; rfl
    change p.u.s.l.jump u.p.price u.B (p.u.p.v.D.f u.x0 u.q) 0 f
    unfold Lot.jump
    rw [h.run.openL f]
    have he1:= h.run.ax
    exact ⟨he.1, span_mono he.2 (by change p.u.A≤ p.u.A*(2*p.u.A+40); nlinarith) he1⟩

end
end Deck
end ExactDerandomization.Plaza

end

section

namespace ExactDerandomization.Plaza
open Relay Swirl Mint _root_.OAI.ExactDerandomization.Sub Counter
namespace Deck
variable (p:Deck)
noncomputable section

lemma era {k r i a}(h:p.u.Tidy)(s:p.Licence h)(ha:a∈p.dom)(hi:i<p.slots):
   ∃ v, atpred (p.takes k i r a) v ∧
        p.net h (forwardp p.u.b p.u.p k i r) (p.at0 0 a) (p.berth a v):= by
   obtain ⟨hw,hv,h1,h2⟩:=p.trackAll h s ha hi
   let flag:=if p.u.s.echo (p.u.hear p.u.child i) a=0 then 0 else 1
   have hc0:= p.march (k:=flag) h ha hw rfl
   cases he:p.f a i with
   | none=>
     rw [show flag=0 from ite_eq_left (h1.2 he)] at hc0
     refine ⟨none,fun b=> ⟨fun hz=>by have := s.entry hz; grind,by simp⟩,.seq hc0
            (.yes ?_ (.edit ?_ hc0.spots.2 hc0.spots.2))⟩
     · rfl
     · rfl
   | some b=>
    have hb:= h2 _ he
    rw [show flag=1 from ite_eq_right (fun hz=>by have hp:= h1.1 hz; grind)] at hc0
    have hk:=p.u.drum (s.wheels b hb)
    have hv0: pledge a i∈p.trace b:=(s.traceL hb).2 ⟨ha,hi,he⟩
    obtain ⟨x,y,hxy⟩:=List.mem_iff_append.mp hv0
    have hzxp: p.net h (pr i) (p.at0 1 a) (p.angi h (Sub.prime i) a) :=
          etches _ _ (i:=1) rfl hc0.spots.2 hv

    let H:=p.angi h (Sub.done (sealG p.u)) b
    have hr:H=(p.hq h).tag (ctg p b) false:= rfl
    have hs : p.now h H := by
       apply (p.u.forge h).yields.adm (ctg p b)
       exact ⟨p.u.root_ok (h:=h) s.well hb,Nat.zero_le _⟩
    let bad:=clearp 0
    have hhbad : p.net h bad (p.angi h (Sub.prime i) a) (p.at0 0 a):=
       etches _ _ rfl hv (p.bitAdm (k:=0) h ha (by omega))
    let Z:= (snag p.u.p).surf k (fun j=>if j=r then clearp 1 else Rake.ply (snag p.u.p).forth j bad) bad
    have hpf {v} (hm:p.net h Z (p.angi h (Sub.prime i) a) v):
        p.net h (forwardp p.u.b p.u.p k i r) (p.at0 0 a) v := by
       refine .seq hc0 (.no ?_ (.seq hzxp hm)); rfl
    by_cases good:r=x.length+1∧(p.trace b).length≤ k
    · have h0:p.takes k i r a b:= ⟨hb,good.2,x,y,hxy,good.1⟩
      refine ⟨some b,fun c=> ⟨fun he=>congrArg some (s.agree h0 he).1,?_⟩,hpf ?_⟩
      · rintro hp; obtain rfl:=Option.some.inj hp; exact h0
      apply (snag p.u.p).climbed hk _ _ bad hxy
      · intro
        rw [ite_eq_left good.1.symm]
        exact etches _ _ rfl hs (p.bitAdm (k:=1) h hb (by omega))
      · intro e; have hz:=good.2; omega
    · refine ⟨none,fun c=> ⟨fun h0=>?_,by simp⟩,hpf ?_⟩
      · obtain rfl:=Option.some.inj (he.symm.trans (s.entry h0))
        exact False.elim (good ⟨uniq2 h0.2.2 ⟨x,y,hxy,rfl⟩ (s.wheels _ hb).unique,h0.2.1⟩)
      · apply (snag p.u.p).climbed hk _ _ bad hxy
        · intro hm
          rw [ite_eq_right (show ¬ x.length+1=r by grind)]
          have hz:= hk.round; rw [hxy] at hz
          have hh:= hz.sever.1.every
                     (fun a b (h:(snag p.u.p).pass (p.hq h) a b)=>h.1)
          exact Rake.follow hh hhbad
        · intro; exact hhbad

lemma beam {k r i b}(h:p.u.Tidy)(s:p.Licence h)(hb:b∈p.dom):
   ∃ v, atpred (fun a=>p.takes k i r a b) v ∧
       p.net h (reversep p.u.b p.u.p k i r) (p.at0 0 b) (p.berth b v):=by
   have hh:=p.u.drum (s.wheels b hb)
   let H:= p.angi h (Sub.done (sealG p.u)) b
   have hs:p.now h H := by
       apply (p.u.forge h).yields.adm (ctg p b)
       exact ⟨p.u.root_ok (h:=h) s.well hb,Nat.zero_le _⟩
   have hp0:p.now h (p.at0 0 b):=p.bitAdm h hb (by omega)
   have hp:p.net h (opn p.u.b) (p.at0 0 b) H:=etches _ _ (i:=0) rfl hp0 hs
   by_cases he:(p.trace b).length≤ k∧0 < r∧r≤(p.trace b).length
   · obtain ⟨w,m,n,hv,hL⟩:= splitup he.2.1 he.2.2
     have hmem:w∈p.trace b:=by simp [hv]
     obtain ⟨a,ha,j,hj,rfl,hf⟩:= (s.trace0 hb).1 hmem
     have h1:p.takes k j r a b:=⟨hb,he.1,m,n,hv,hL⟩
     have ht:=(p.trackAll h s ha hj).2.1
     by_cases hg:j=i
     · subst j
       refine ⟨some a,fun c=> ⟨fun hy=>congrArg some (p.back0 h1 hy).1,?_⟩,.seq hp ?_⟩
       · intro h; obtain rfl:=Option.some.inj h; exact h1
       apply (snag p.u.p).chose hh
       · intro _
         refine ⟨_,_,_,hv,hL,.yes ?_ (etches _ _ rfl ht (p.bitAdm (k:=1) h ha ?_))⟩
         · rw [gear_at]; simp [pledge,gem0]
         · omega
       intro; contradiction
     · refine ⟨none,fun c=>⟨fun hy=>False.elim (hg (p.back0 h1 hy).2),by simp⟩,.seq hp ?_⟩
       apply (snag p.u.p).chose hh
       · intro _
         refine ⟨_,_,_,hv,hL,.no ?_ ?_⟩
         · rw [gear_at]
           have hz:Sub.prime j≠Sub.prime i:=fun e=> hg ((pledge_eq (a:=a) (c:=a) (b:=j) (d:=i)).1
                               (congrArg (fun v=>gem0 v a) e)).2
           simp [pledge,hz,gem0]
         · rw [hL]
           have hy : p.net h (clearp 0) H (p.at0 0 b):=etches _ _ rfl hs hp0
           have hm:=hh.round; rw [hv] at hm
           have hq:= hm.sever.1.both (w:=fun a b=> (p.hq h).acts (snag p.u.p).back
                                          ((p.hq h).tag a false) ((p.hq h).tag b false)) (fun y z h=>h.2)
           have hc:=Rake.follow hq hy
           rw [List.length_reverse] at hc; exact hc
       intro; contradiction
   · refine ⟨none,fun a=> ⟨fun hh=>False.elim (he ⟨hh.2.1,(rimmem hh.2.2).2⟩),by simp⟩,.seq hp ?_⟩
     apply (snag p.u.p).chose hh
     · intro; contradiction
     intro
     exact etches _ _ rfl hs hp0

end
end Deck
end ExactDerandomization.Plaza

end

section

namespace ExactDerandomization.Plaza
open Rill Swirl _root_.OAI.ExactDerandomization.Sub Mint Relay Counter Finset

lemma width (S : Finset ℕ)(f:ℕ→ℕ)(o): countgt S f o+tinc S f o=countge S f o:=by
   let v:=S.filter fun i=> o<f i; let w:= S.filter fun i=>f i=o
   have hp : Disjoint v w:=by simp [v,w,Finset.disjoint_left]; omega
   have hz : v∪ w= S.filter (fun i=> o≤ f i):= by ext i; simp [v,w]; grind
   change _+_= #_
   rw [← hz,card_union_of_disjoint hp]; rfl

lemma segment {l n o} : countge l n (o+1)=countgt l n o:=rfl

end ExactDerandomization.Plaza

end

section

namespace ExactDerandomization.Plaza
open Rill Swirl _root_.OAI.ExactDerandomization.Sub Mint Relay Counter Finset
namespace Isle
noncomputable section
namespace Wrap
variable {s:Isle} {h:s.u.Tidy} (p:s.Wrap h)
include p
omit p in
include h in
lemma hc0 : 1 ≤ s.u.p.price:=by
   have he : 1 ≤ s.u.A:=h.run.ax
   change 1 ≤ s.u.A*(2*s.u.A+40)
   nlinarith
omit p in
lemma dollar {i}(hi:i ≤ s.k+1):
   span s.speed 1 s.u.B.t s.u.B.t (lb i+1):=by
   have he:=lb_le_inc i
   unfold span speed; nlinarith
lemma person {i}(he:i ≤ s.P) : s.u.s.l.state s.u.p.price s.u.B (s.ball h i):=by
   apply ((s.u.forge h).yields).adm (s.slot i)
   exact ⟨s.u.root_ok (h:=h) (p.ok i he) p.fixedc,Nat.zero_le _⟩

lemma shortterm {i j}(hi:i ≤ s.P)(hj:j≤ s.k+1):
   s.u.s.l.state s.pay1 s.u.B (s.term i j):=by
   have hz:=p.person hi; have hhC:=(hc0 (s := s) (h := h))
   have hw:1 ≤ s.u.B.w:=h.run.wp
   have hu: span s.pay1 s.u.B.w s.u.B.t 0 (lb (enc (j,(s.ball h i).1))+1):=
       holdcap hz.2 (movespan ((dollar (s := s)) hj) hw) (by unfold pay1; omega)
                      (by unfold speed; omega) hhC
   exact ⟨hz.1,hu⟩
lemma wider {i j}(hi:i ≤ s.P)(hj:j≤ s.k+1):
   s.u.s.l.state s.pay s.u.B (s.term i j):=by
   have hz:=p.shortterm hi hj
   have ht:=(hc0 (s := s) (h := h))
   have hc1:1 ≤ s.pay1:=by unfold pay1; omega
   exact ⟨hz.1,span_mono hz.2 (by unfold pay; omega) hc1⟩

lemma circul {i} (he:i ≤ s.P):
   (snag s.u.p).Circuit (s.hall2 h) (s.slot i) (s.wheel i):= by
   have hz:= s.u.drum (p.orbit i he)
   refine ⟨hz.round.every ?_,hz.init,hz.others⟩
   intro a b hh
   have h1:s.u.p.price≤ s.pay1:=by unfold pay1; omega
   exact ⟨hh.1.mono h1 (hc0 (s := s) (h := h)),hh.2.mono h1 (hc0 (s := s) (h := h))⟩

lemma harvest {i t}(hi:i ≤ s.P)(ht:t=min (s.wheel i).length (s.k+1)):
   (s.hall2 h).acts ((snag s.u.p).gather (s.k+1) WheelTop.full) (s.ball h i) (s.term i t):=by
   have ht0:t ≤ s.k+1:=by omega
   subst t
   apply (snag s.u.p).attained (p.circul hi)
   have hz:=p.person hi
   have hA:s.u.s.l.state s.pay1 s.u.B (s.ball h i):=
     ⟨hz.1,span_mono hz.2 (by unfold pay1; omega) (hc0 (s := s) (h := h))⟩
   exact etches _ _ rfl hA (p.shortterm hi ht0)

omit p in
lemma sound {i t}(_:i ≤ s.P)(ht:t ≤ s.k)(hp:0 < i) :
    (gear _ s.p.busyK).f s.u.x0 (s.u.q,s.term i t)=true:=by
    change (gear _ s.p.busyK).f s.u.x0 (s.u.q,Pause (WheelTop.minPt t (s.P+i)) _)=true
    rw [gear_at]
    simp [WheelTop.busy,ht,WheelTop.point,pan,Sub.done,P,hp]
omit p in
lemma off0 {i t}(he:s.k<t ∨ i=0) :
    (gear _ s.p.busyK).f s.u.x0 (s.u.q,s.term i t)=false:=by
    change (gear _ s.p.busyK).f s.u.x0 (s.u.q,Pause (WheelTop.minPt t (s.P+i)) _)=false
    rw [gear_at]; simp [WheelTop.busy,WheelTop.point,pan,P,Sub.done]
    omega

lemma plusstep {i j m n u}(hi:i ≤ s.P)(ht:j ≤ s.k)(hp:0 < i)
    (hm:m=min (s.wheel i).length (s.k+1))
    (hn:n=min (m+j) (s.k+1))(hu:u=(if n ≤ s.k then i-1 else i)):
    s.way s.pay s.p.per (s.term i j) (s.term u n):= by
    have hA:=(hc0 (s := s) (h := h))
    have hl:1 ≤ s.pay1:=by unfold pay1; omega
    have he: s.way s.pay (Cog.focus WheelTop.ang _) (hold j (s.ball h i)) (hold j (s.term i m)):=
        Cog.focus_word WheelTop.ang (d:=1)
            (show s.way s.pay1 _ _ _ from by
              have ht:= p.harvest hi hm
              change Lot.Mane s.u.s.l s.pay1 s.u.B (s.u.v.D.f s.u.x0 s.u.q) _ _ _ _ at ht
              rw [h.gap0] at ht; exact ht)
            rfl ((dollar (s := s)) (show j ≤ s.k+1 by omega))
            (show 1 ≤ s.u.B.w from h.run.wp) (by unfold pay; omega) hl
                     (by unfold speed; omega)
    apply Lot.Mane.seq he
    apply etches _ _ (i:= (j,(s.term i m).1)) ?_ he.spots.2 (p.wider (by split at hu<;>omega) (by omega))
    change s.p.update s.u.x0 (s.u.q,j,enc (WheelTop.minPt m (s.P+i)))=WheelTop.minPt n (s.P+u)
    by_cases hx:j+m ≤ s.k
    · have hv : n=m+j:=by omega
      have hs:n ≤ s.k:=by omega
      rw [hu,ite_eq_left hs,hv]
      simp [WheelTop.update,WheelTop.minPt,WheelTop.point,pan,Sub.done,show s.P+i-1=s.P+(i-1) by omega,Nat.add_comm j m,show m+j ≤ s.k by omega]
    · have hn:n=s.k+1:=by omega
      have hs:¬ n≤ s.k:=by omega
      rw [hu,ite_eq_right hs,hn]; simp [WheelTop.update,WheelTop.minPt,hx]

lemma runout {i}(hi:i ≤ s.P)(ht:s.cur i ≤ s.k):
     ∃ n,n ≤ s.k+1 ∧
      s.way s.pay s.p.hunt (s.term i (s.cur i)) (s.term (rankN s.S s.tag s.k) n):=by
    induction i with
    | zero=>
      have hp: rankN s.S s.tag s.k=0:= by
        by_contra hz
        exact not_lt.mpr ht (aboveN.1 (show 0 < rankN s.S s.tag s.k by omega))
      rw [hp]
      exact ⟨_,ht.trans (by omega),.stop ((off0 (s := s)) (Or.inr rfl)) (p.wider hi (by omega))⟩
    | succ i ih=>
      let m:=min (s.wheel (i+1)).length (s.k+1)
      let n:=min (m+s.cur (i+1)) (s.k+1)
      have hf : n= min (s.cur i) (s.k+1):=by
         unfold n m; rw [← p.sites _ hi (by omega)]; have he:=width s.S s.tag (i+1)
         rw [segment] at he; unfold cur; omega
      have he:= (sound (s := s)) hi ht (by omega)
      by_cases hm:n ≤ s.k
      · have h0:n=s.cur i:=by omega
        obtain ⟨j,hj,hx⟩:= ih (by omega) (by omega)
        refine ⟨j,hj,.more he ?_ hx⟩
        have hs:i = (if n ≤ s.k then (i+1)-1 else (i+1)):=by simp [hm]
        rw [← h0]
        exact p.plusstep hi ht (by omega) (m:=m) rfl rfl hs
      have ht0:n ≤ s.k+1:=by omega
      refine ⟨n,ht0,.more (y:=s.term (i+1) n) he ?_ ?_⟩
      · exact p.plusstep hi ht (by omega) (m:=m) rfl rfl (Eq.symm (ite_eq_right hm))
      have hz : i+1=rankN s.S s.tag s.k:= by
        have h1 := Nat.le_of_lt (aboveN (S:=s.S) (p:=s.tag) (k:=s.k) (i:=i)|>.2
                                                  (show s.k < s.cur i by omega))
        have h3:i+1 ≤ rankN s.S s.tag s.k:= aboveN (S:=s.S) (p:=s.tag) (k:=s.k) (i:=i)|>.2
                                                     (show s.k < s.cur i by omega)
        have h2: ¬ i+1 < rankN s.S s.tag s.k := mt aboveN.1 (not_lt_of_ge ht)
        omega
      rw [← hz]
      exact .stop ((off0 (s := s)) (Or.inl (by omega))) (p.wider hi ht0)

lemma support0 {i}(he:i≤32): s.u.s.l.state s.pay s.u.B (s.line i):=by
   have hp:=(hc0 (s := s) (h := h)); have h2:20 ≤ s.pay:=by unfold pay pay1 speed; omega
   have h3: lb i≤6:=lb_mono (y:=32) he
   have hh:1 ≤ s.u.B.w:=h.run.wp
   refine ⟨h.run.hands _ p.fixedc,?_⟩
   change span s.pay s.u.B.w s.u.B.t 0 (lb i+1)
   unfold span; nlinarith [Nat.mul_le_mul_left (s.pay*s.pay) hh]
theorem cash: s.way s.pay s.p.track (s.line 0) (s.line (codeQ (rankN s.S s.tag s.k))):=by
   have hz : s.cur s.P=0:=by
      unfold cur countgt; rw [card_eq_zero,filter_eq_empty_iff]; intro x hx
      exact not_lt.mpr (p.boundt _ hx)
   obtain ⟨n,hn,hh⟩:= p.runout (i:=s.P) le_rfl (by rw [hz]; omega)
   rw [hz] at hh
   refine .seq (etches _ _ (i:=0) ?_ (p.support0 (i:=0) (by omega)) hh.spots.1)
                      (.seq hh (etches _ _ ?_ hh.spots.2 (p.support0 (i:=codeQ (rankN s.S s.tag s.k)) ((rangeQ _).trans (by omega)))))
   · change WheelTop.minPt 0 (s.P*2)=WheelTop.minPt 0 (s.P+s.P); rw [show s.P*2=s.P+s.P by omega]
   · change s.p.chart s.u.x0 (s.u.q,WheelTop.minPt n (s.P + rankN s.S s.tag s.k))=codeQ (rankN s.S s.tag s.k)
     simp [WheelTop.chart,WheelTop.point,Sub.done,pan,P]
end Wrap
end
end Isle
end ExactDerandomization.Plaza

end

section

namespace ExactDerandomization.Plaza
open Relay Mint _root_.OAI.ExactDerandomization.Sub Swirl Counter Rill Finset

lemma width0 (w t) : (rakeword w t).length=t+1:=by induction t <;> simp_all [rakeword,Nat.add_assoc]

lemma checked_max {w T V} (h:Checked w V T){t}(ht:t≤T):
    lb (enc (w t)) ≤ 3*(t+4)+2 := by
   apply Zbound _ _ (by omega)
   have hh:=abs_le.1 (h.2 t ht); obtain ⟨hp,he⟩:=abs_le.1 h.1
   have hz: |(w t:ℝ)|≤ 2^t+2:= by
      apply abs_le.2
      have ht : (0:ℝ)<2^t:=by positivity
      constructor <;> nlinarith
   have hi : -( (2:ℤ)^t+2)≤w t ∧ w t≤ (2:ℤ)^t+2:=by exact_mod_cast abs_le.1 hz
   have h1 : (w t).natAbs ≤ (2:ℕ)^t+2:=by
      generalize hw:w t=r at *
      have hf: ((2:ℕ)^t:ℤ)=2^t:=by push_cast; rfl
      omega
   rw [pow_add]
   have hh:(1:ℕ)≤ 2^t:=Nat.one_le_pow _ _ (by omega)
   omega

lemma land (w:Tape)(T:ℕ)(L:ℕ)(h:enc (0:ℤ)≤L)(hz:∀ i≤T,enc (w i)≤L):
    Scan L neigh (enc (0:ℤ)) (rakeword w T) (enc (w T)):=by
   induction T with
   | zero=>
     refine .cons h ?_
     rw [neigh,dec_round,dec_round, dsign,ite_eq_left rfl, mul_zero,zero_add]; exact .nil (hz _ le_rfl)
   | succ T ih=>
     rw [rakeword]
     have hp:= Grid.Scan.snatch (ih (fun i hi=>hz i (by omega))) (p:=enc (w (T+1)))
                    (a:=enc (dsign w (T+1))) ?_ (hz _ le_rfl)
     · exact hp
     rw [neigh,dec_round,dec_round]
     congr 1; simp [dsign]

lemma high_mesh (l:List ℕ): l.length+1≤lb (mesh l):=by
   induction l with
   | nil=> exact le_rfl
   | cons v l ih=> rw [List.length_cons,measure_mesh]; omega
lemma cutcorrect {w T V} (x) (h:Checked w V T) :
      cutter x (mesh (rakeword w T))=enc (w T):= by
    let u:=mesh (rakeword w T)
    have ho (q:ℕ)(hv:lb q≤3*(T+4)+2) : q ≤ pot u:= by
       apply (below q).le.trans
       rw [pot,caplen,← pow_mul]
       have ht:= high_mesh (rakeword w T)
       rw [width0] at ht
       apply Nat.pow_le_pow_right (by omega); unfold u; omega
    refine exact_sweep (l:=rakeword w T) (land w T (pot u) ?_ ?_) rfl
    · apply ho; rw [show lb (enc (0:ℤ))=4 by decide]; omega
    intro t ht; apply ho
    have he:= checked_max h ht; omega

lemma chaints {u:Quill}{p c t:ℕ}{w:Tape}
   (hz:∀ i ≤ t,u.s.echo (u.garnish p i) c=enc (dsign w (t-i))) :
    u.chainR p c (t+1)=mesh (rakeword w t):= by

   suffices h:∀ n ≤ t+1,
       let l:= rakeword w t
       u.chainR p c n = mesh (l.drop (t+1-n)) by simpa using h (t+1) le_rfl
   have hs (l:List ℕ)(k:ℕ)(e:k<l.length):
       l.drop k = l[k] :: l.drop (k+1) :=by
       exact List.drop_eq_getElem_cons e
   have hm (j:ℕ)(i:ℕ)(he:i<(rakeword w j).length):
         (rakeword w j)[i]=enc (dsign w i):=by
      induction j with
      | zero=>simp only [rakeword,List.length_cons,List.length_nil] at he; have : i=0:=by omega
              subst i; simp [rakeword]
      | succ j ih=>
         unfold rakeword
         rw [List.getElem_append]
         split
         · apply ih
         next hp=>
           rw [width0] at he hp
           have he : i=j+1:=by omega
           subst i; simp [width0]
   intro n he; dsimp only
   induction n with
   | zero=>simp [width0,Quill.chainR,forNat,List.drop_of_length_le,mesh]
   | succ n ih=>
     rw [u.chain_next, ih (by omega),hz n (by omega),hs (rakeword w t) (t+1-(n+1)) (by rw [width0]; omega),mesh,hm]
     rw [show t+1-(n+1)=t-n by omega,show t+1-n=t-n+1 by omega]

lemma tag_est {w:Tape}{x:ℝ}{t} (hx:0≤x) (h:Checked w x t) :
    |(tagsA (2^t) w t:ℝ)-2^t*x|≤ 2 := by
    have hz:=h.2 t le_rfl; obtain ⟨ha,hb⟩:=abs_le.1 h.1
    have he:0≤ (2:ℝ)^t:=by positivity
    unfold tagsA
    by_cases hk:w t<0
    · rw [show (w t).toNat=0 by omega]; simp
      obtain ⟨hz,hg⟩:=abs_le.mp hz
      have ht: (w t:ℝ)<0:=by exact_mod_cast hk
      rw [abs_of_nonneg hx]; nlinarith
    have ht: ((w t).toNat:ℝ)=(w t:ℝ):= by
       exact_mod_cast (show ((w t).toNat:ℤ)=w t by omega)
    push_cast; rw [ht]
    rcases le_total (w t:ℝ) (2^t) with hp|hp
    · rw [min_eq_right hp]; exact hz
    rw [min_eq_left hp,abs_le]
    obtain ⟨h1,h2⟩:= abs_le.mp hz
    constructor <;> nlinarith

lemma stringentQ {u:Quill}{t i} (h: u.Tidy) (he:u.H=t+1) (hi:i ≤ 2^t):
    u.Stringent (2^t+i) := by
   unfold Quill.Stringent; rw [he]
   have ht:lb (2^t)≤lb (2^t+i):=lb_mono (by omega)
   have hp:lb (2^t+i)≤lb (2^(t+1)):=lb_mono (by rw [pow_succ];omega)
   rw [lb_shift] at hp ht; have hb:=h.gain
   refine ⟨ht,?_⟩; nlinarith

end ExactDerandomization.Plaza

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_CatalyticComparison
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD _root_.OAI.ExactDerandomization.Relay.instWireInt
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.Reed.Board.centeral _root_.OAI.ExactDerandomization.Reed.Board.numbers _root_.OAI.ExactDerandomization.Sub.decname
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Catalytic comparison of encoded identifiers and bounded traversal operations.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Glass
open Relay Counter Finset NatD

namespace Rod
variable (p:Rod)
lemma pigment (b u x):p.mix b u x < p.F:= by
    unfold mix F; apply under; intro i _
    apply enoughS; have := p.M4; omega

lemma stay (b x) {v}(h:p.proper v): p.proper (p.first b x v) ∧ p.proper (p.second b x v) ∧
               p.proper (p.pointR b x v) ∧ p.proper (p.pointZ b x v):=by
   have hM:=p.M4; have he:0< p.M:=by omega
   exact ⟨⟨p.pigment ..,enoughS _ he,h.2.2⟩,⟨h.1,enoughS _ he,h.2.2⟩,
           ⟨p.pigment ..,h.2⟩,⟨h.1,enoughS _ he,h.2.2⟩⟩
end Rod
end ExactDerandomization.Glass

end

section

namespace ExactDerandomization.Glass
open Relay Counter

namespace Vase
variable (v:Vase)
namespace Den
variable (a:Den)
lemma affordable {h}(hk:a.good ) (ht:lb h ≤ 6*a.k*a.d)
    (i ) (e:i ≤ a.l.F.limit):a.l.state a.charge a.rootD (h,i):=by
   obtain ⟨p,g,f⟩:=hk
   refine ⟨e,?_⟩; unfold span; dsimp only [rootD,charge]
   nlinarith [Nat.mul_le_mul_left a.k f, show 6*a.k ≤10*a.k by omega,
           Nat.mul_le_mul_left (10*a.k*(10*a.k)) f]
lemma fit {q z}(hk:a.good ) (ht:lb z  ≤ 6*a.k*a.d ) (h:a.pull q):
     a.l.jump a.charge a.rootD a.d z q:=by
   obtain ⟨h1,h2,h3⟩:=hk; obtain ⟨ha,hb⟩:=h
   refine ⟨ha,?_⟩; change span _ (a.w-_) 0 _ _
   rw [hb]; unfold span; dsimp only [charge]
   have hw:a.d ≤ a.w-(a.l.book q).w:=by omega
   nlinarith [Nat.mul_le_mul_left (10*a.k*(10*a.k)) hw]
lemma sizeQ {x}(_:a.good ) (ht:a.bit x):lb x ≤ 6*a.k*a.d:=by unfold bit at ht; nlinarith
lemma bsize {x y:ℕ}(h:a.good ) (ht:a.bit x ) (hz:a.bit y):lb (enc ((x,y):Belt))  ≤ 6*a.k*a.d:=by
   have he : lb (enc (x,y))≤2*lb x+lb y+2:=measure_pair _ _
   unfold bit at *; obtain ⟨hx,hv,ht'⟩:=h
   nlinarith
lemma bit0 (h:a.good): a.bit 0:= by unfold bit; rw [lb_zero]; obtain ⟨hv,hx,hc⟩:=h; nlinarith
end Den

lemma perform {s:Den} (h:s.good ) (x h0:ℕ) (hc:s.bit h0)
    (he:s.pull (v.ask.f s.l.x s.q))
    (hy:s.atCall (v.ask.f s.l.x s.q) x (h0,x)):
    s.meets v.start (0,x) (h0,x):=
   let ht:=hy.fits.2.2.1
   .toss rfl rfl (s.affordable h (s.sizeQ h (s.bit0 h)) _ ht)
      (s.affordable h (s.sizeQ h hc) _ ht) (s.fit h (s.sizeQ h (s.bit0 h)) he) hy

lemma arrives {s:Den} (h:s.good){x y h0 w z i:ℕ} (ht:s.bit h0 ) (hb:s.bit i)
   (hs:s.meets v.start (0,x ) (h0,x) ) (he:h0 ≠0)
   (hf:∀ b,s.pull ((v.probe b).f s.l.x (s.q,h0)))
   (hp:s.atCall ((v.probe true).f s.l.x (s.q,h0)) x (1,y))
   (hg:s.atCall ((v.probe false).f s.l.x (s.q,h0)) z (1,w))
   (hE:v.dives.f s.l.x (s.q,h0)=true →
                s.pull (v.bud.f s.l.x (s.q,h0)) ∧ s.atCall (v.bud.f s.l.x (s.q,h0)) y (i,z))
   (hD:v.dives.f s.l.x (s.q,h0)=false → v.next.f s.l.x (s.q,h0,y)=(i,z)):
    s.meets v.play (0,x) (i,w):=by
   have hx:=s.sizeQ h ht; have hi:=s.bsize h ht hb
   have hu:=s.affordable h hx y hp.fits.2.2.1
   have hA:=s.affordable h hi z hg.fits.1.2.1
   have h1:s.meets v.ahead (h0,x ) (h0,y) :=
                 .toss rfl rfl hs.spots.2 hu (s.fit h hx (hf true)) hp
   have h2: s.meets v.lance (h0,y) (enc (h0,i),z):=by
      cases he:v.dives.f s.l.x (s.q,h0)
      · apply Lot.Mane.no he
        apply Lot.Mane.edit ?_ hu hA
        change v.seed _ _=_; unfold seed budfeed; dsimp only
        rw [hD he]
      · obtain ⟨hf,hp⟩:= hE he
        exact .yes he (.toss rfl rfl hu hA (s.fit h hx hf) hp)
   apply Lot.Mane.seq hs
   apply Lot.Mane.no (show decide (h0=0)=false by simp [he])
   refine .seq h1 (.seq h2 (.toss ?_ ?_ hA (s.affordable h (s.sizeQ h hb) _ hg.fits.2.2.1)
                       (s.fit h hi (hf false)) hg))
   · change v.headQ ..=_; simp [headQ]
   · change lastQ s.l.x _=_; simp [lastQ]

lemma failed {s:Den} {x} (hv:s.meets v.start (0,x ) (0,x)):
   s.meets v.play (0,x ) (0,x):= .seq hv (.yes rfl (.edit rfl hv.spots.2 hv.spots.2))

end Vase
end ExactDerandomization.Glass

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
end Hie
end
end ExactDerandomization

end

section

namespace ExactDerandomization.Hie
noncomputable section
open Analysis Finset

lemma inside {M x j : ℕ} {S : Domain} (h:x∈S) (e:j<M) : radix M x j∈copyZone M S :=
    mem_image.2 ⟨(x,j),mem_product.2 ⟨h,mem_range.2 e⟩,rfl⟩
lemma repr_copy {M x} {S:Domain} (h:x∈copyZone M S) :
    ∃ y∈S,∃ j<M, x=radix M y j := by
  obtain ⟨⟨y,j⟩,e,rfl⟩:=mem_image.1 h
  exact ⟨y,(mem_product.1 e).1,j,mem_range.1 (mem_product.1 e).2,rfl⟩

namespace Stg
variable (P : Stg) (n : ℕ) [Fact n.Prime]

lemma mpos : 0 < P.p.M := by have := P.p.mOK; omega

end Stg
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

lemma reach (H : Prize) (k) {x} (hx:x∈H.P.S) :
     child H x k ∈ (H.iterate n k).P.S := by
   induction k with
   | zero=>exact hx
   | succ k ih=>
     have he := inside ih H.P.mpos
     simp only [child,iterate,plus,Stg.next,par]; exact he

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

lemma dp : 0 < delta := by norm_num [delta,A]

lemma TS.nn {z C f} (h : TS z C f) x r q : 0≤ f.eval x r q :=
  mul_nonneg (mul_nonneg (h.start.nn x) (h.row.nn r)) (h.quo.nn q)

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
-- module Solutions.OAIQ527.Logspace_CompressionBounds
attribute [-simp] _root_.OAI.ExactDerandomization.Aurora.Folk.lowF
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Row compression, shutdown thresholds, and accumulated approximation error.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! Scalar, entry and row helpers for the full-array compression. -/
namespace ExactDerandomization.Buf
noncomputable section
open Analysis At Hie Finset

/- scalar helpers -/
lemma sat_id {x u:ℝ} (h:|x|≤u) : sat u x=x := by
   obtain ⟨h,e⟩:=abs_le.1 h; simp [sat,clip,h,e]
lemma sat_eq_min {x u:ℝ} (h: -u ≤ x) : sat u x = min u x := by simp [sat,clip,h]
lemma sat_abs {x u:ℝ} (h:0≤u) : |sat u x| = min u |x| := by
   rcases le_total 0 x with h0|h0
   · have he := le_trans (neg_nonpos.2 h) h0
     rw [sat_eq_min he,abs_of_nonneg (le_min h h0),abs_of_nonneg h0]
   rw [abs_of_nonpos h0]; unfold sat clip
   rw [min_eq_right (max_le (by linarith) (by linarith))]
   rw [abs_of_nonpos (max_le (by linarith) h0)]; grind
lemma sat_size {u:ℝ} (h:0≤u) (x : ℝ) : |sat u x| ≤ u := by rw [sat_abs h]; exact min_le_left ..
lemma sat_add {r h d x y : ℝ} (hh:|d|+r≤h) (he : sat h x=sat h y) (hg: 0 ≤ r) :
    sat r (x+d)=sat r (y+d) := by
   unfold sat clip at he
   have h1:=le_abs_self d; have h2:=neg_le_abs d
   unfold sat clip
   grind

end
end ExactDerandomization.Buf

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
lemma mass_mono {r k:ℕ}(h:r ≤ k)(d:ℕ):massB r d ≤ massB k d:=by
    unfold massB; gcongr ;norm_num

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
lemma neg0 (he:Chor p c T s f x) : Chor p c T s (diff zeroE f) (-x):=by
    simpa using h.dubs h.sil he
lemma clips (he:Chor p c T s f x)(hg:Chor p c T s g y): Chor p c T s (clippy f g) (sat x y):=
     h.lo0 he (h.up0 (h.neg0 he) hg)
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

/-! Configuration reduction: numerical encoding.
Positions on work tapes represented relatively, by two binary stacks. Absolute
head positions are not observed by the machine; space bounds on the original
run give polynomial bounds on these relative encodings.
-/
namespace ExactDerandomization.Base

lemma bit_push (n k : ℕ) (b : Bool) : bit (push b n) (k+1)=bit n k := by rw [bit,div_push]
lemma bit_zero (k : ℕ) : bit 0 k=false := by induction k <;> simp_all [bit,front]

lemma Zipped.read {w z A} (h : Zipped w z A) : front A.2=w z := by simpa [bit] using h.2 0

lemma upd_ne (w : ℤ → Bool) (b) (z z' y : ℤ) (e : z'≠z) (h : z'=y) :
    Function.update w z b z' = w y := by simp [e,← h]

lemma Zipped.move {w z A} (h : Zipped w z A) (b : Bool) (d : Direction) :
    Zipped (Function.update w z b) (d.move z) (A.act b d) := by
  obtain ⟨hl,hr⟩ := h
  cases d with
  | stay =>
    dsimp [Zipped,Direction.move,Zip.act]
    constructor
    · intro j; rw [hl, upd_ne w b z _ _ (by omega) rfl]
    · intro j
      cases j with
      | zero => simp [bit]
      | succ j => rw [bit_push,← bit,hr,upd_ne w b z _ _ (by omega) rfl]
  | right =>
    dsimp [Zipped,Direction.move,Zip.act]
    constructor
    · intro j
      cases j with
      | zero => simp [bit]
      | succ j =>
        rw [bit_push,hl,upd_ne w b z _ (z-1-j) (by omega) (by omega)]
    · intro j; rw [← bit,hr,upd_ne w b z _ _ (by omega) (show z+1+j=z+(↑(j+1):ℤ) by omega)]
  | left =>
    dsimp [Zipped,Direction.move,Zip.act]
    constructor
    · intro j
      rw [← bit,hl,upd_ne w b z _ _ (by omega)
                         (show z-1-1-j=z-1-↑(j+1) by omega)]
    · intro j
      cases j with
      | zero =>
        have e := hl 0
        simp only [bit,Nat.cast_zero,sub_zero] at e
        simp [bit,e]
      | succ j =>
        cases j with
        | zero => simp [bit]
        | succ j =>
          rw [bit_push,bit_push, ← bit,hr,upd_ne w b z _ _ (by omega)
                  (show z-1+↑(j+1+1)=z+↑(j+1) by omega)]

lemma trunc_bits (m n : ℕ) (h : ∀ j, m≤j → bit n j=false) : n<2^m := by
  induction m generalizing n with
  | zero =>

    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases e : n=0
      · simp [e]
      have he := ih (n/2) (by omega) (fun j _=> h (j+1) (by omega))
      have ht := h 0 (by omega)
      simp [bit,front] at ht; simp at he; simp; omega
  | succ m ih =>
    have he := ih (n/2) (fun j e=> h (j+1) (by omega))
    rw [pow_succ]; omega

lemma Zipped.bound {w z A} {s : ℕ} (h : Zipped w z A)
    (hp : |z| ≤ (s:ℤ)) (hh : ∀ v, (s:ℤ) < |v| → w v=false) :
    A.1<2^(2*s+1) ∧ A.2<2^(2*s+1) := by
  rw [abs_le] at hp
  constructor <;> apply trunc_bits <;> intro j hj
  · rw [h.1, hh]; rw [lt_abs]; omega
  · rw [h.2, hh]; rw [lt_abs]; omega

end ExactDerandomization.Base

end

section

namespace ExactDerandomization.Base

namespace R
variable {q w h : ℕ} (M : Machine q w h)

lemma minput_fin (x : Word) (i : Fin (x.length+2)) (d : Direction) :
    minput x i d = (d.moveInput i).val := by
  cases d <;> simp [minput, Direction.moveInput]
  split <;> omega

variable {M}

lemma OK.state {x : Word} {t A} {c : Configuration q w h x.length} (hc : OK t A c) :
    A.state q = c.state := by ext; simp [R.state,hc.st,Nat.mod_eq_of_lt c.state.isLt]

lemma OK.next {x : Word} {t A} {c : Configuration q w h x.length} (hc : OK t A c)
    (b : Bool) :
    OK (t+1) (A.step M x b) (M.step x b c) := by
  have hs : A.state q = c.state := hc.state (x:=x)
  cases hb : M.output c.state with
  | some v =>
    have he : M.step x b c=c := by simp [Machine.step,hb]
    rw [he]; constructor
    · simp [step,hc.tm]
    · simp [step,action,out,hs,hb]
    · simp [step,action,out,hs,hb,minput,hc.inp]
    · intro k; simpa [step,action,out,hs,hb,Zip.act] using hc.tapes k
  | none =>
    let u := M.transition c.state (fun i => readInput x (c.inputPos i))
                  (fun k=> c.work k (c.workPos k)) b
    have he : A.action M x b=u := by
      have hh (k) := Zipped.read (hc.tapes k)
      simp [R.action,out,u,hs,hb,hc.inp,hh]
    constructor
    · simp [step,hc.tm]
    · simp [step,he,u,Machine.step,hb]
    · intro i
      simp only [step,he,hc.inp,minput_fin, Machine.step,hb]; rfl
    · intro i
      simp only [step,he,Machine.step,hb]
      exact (hc.tapes i).move (u.write i) (u.workMove i)

variable (M)
lemma runs_OK (x : Word) (coins : CoinTape) (t) :
    OK t (runs M x coins t) (M.run x coins t) := by
  induction t with
  | zero =>
    constructor
    · rfl
    · rfl
    · intro i; rfl
    · intro k; exact ⟨bit_zero,bit_zero⟩
  | succ t ih => exact ih.next _

lemma runs_small (x : Word) (coins : CoinTape) {cs k e : ℕ}
    (ht : ∀ t, M.spaceThrough x coins t ≤ cs * Nat.clog 2 (x.length+2))
    {t : ℕ} (he : t ≤ polynomialClock k e x.length) :
    (runs M x coins t).Small (radix q cs k e x.length) := by
  let n := x.length
  have ok := runs_OK M x coins t
  simp only [Small, ok.tm, ok.st, ok.inp, radix]
  refine ⟨by omega, by have := (M.run x coins t).state.isLt; omega, ?_, ?_⟩
  · intro i; have := ((M.run x coins t).inputPos i).isLt; omega
  · intro i
    let s := cs * Nat.clog 2 (n+2)
    have hv := @Zipped.bound ( (M.run x coins t).work i) _ _ s (ok.tapes i)
      (le_trans (M.workPos_abs_le_space x coins t i)
         (show (M.spaceThrough x coins t : ℤ) ≤ (s:ℤ) by exact_mod_cast ht t))
      (M.work_eq_false_outside ht t i)
    have hz : 2^(2*s+1) ≤ 2*(2*(x.length+2))^(2*cs) := by
      have e : 2*s=Nat.clog 2 (n+2)*(2*cs) := by dsimp [s] <;> ring
      rw [e,pow_succ,pow_mul,Nat.mul_comm _ 2]
      exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (two_pow_clog_le _) _)
    omega

end R
end ExactDerandomization.Base

end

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

lemma visited (e : Space P) (x : Word) (coins t) (h : t≤P.clock x) :
    P.row x (P.walker x coins t) = R.runs P.mach x coins t ∧
      P.legal x (R.runs P.mach x coins t) ∧ (R.runs P.mach x coins t).tm=t := by
  have H := @R.runs_small q w _ P.mach x coins P.cs P.c P.k (e x coins) t h
  have I := R.runs_OK P.mach x coins t
  exact ⟨R.recov_id H,⟨H,I.st ▸ ((P.mach.run x coins t).state).isLt⟩,I.tm⟩

lemma mem_first (e : Space P) (x) : P.first x∈ P.dom x := by
  let coins : CoinTape := fun _=>false
  obtain ⟨h,k,_⟩ := P.visited e x coins 0 (Nat.zero_le _)
  exact P.mem (n:=P.walker x coins 0) (h.symm ▸ k)

end Source
end ExactDerandomization.Base

end

section

namespace ExactDerandomization.Base

open Counter

variable {w h q : ℕ}

namespace Source

variable (P : Source q w h)

lemma eFirst : E (fun x _=>P.first x) :=
  RE.code (f:=fun _ _=>R.start P.mach)
     ⟨E.const _,E.const _,fun _=>E.const _,fun _=>E.const _,fun _=>E.const _⟩ P.eRad

end Source
end ExactDerandomization.Base

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorInterfaces
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed
attribute [-simp] _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI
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

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset Scheme Glass.Rod Dome _root_.OAI.ExactDerandomization.Sub

namespace Cone
variable (p:Cone)
namespace ConeX
variable (r:ConeX)
noncomputable section

lemma little {v A k q f}(ht:100*r.e ≤ k){a i h z j:ℕ}(hm:r.BaseX p a i)(he:r.wideQ a h)(hx:r.wideQ a z)
     (hr:j ≤ 5):
    (r.pen p v A k q f).little a (r.ambient p a i h z j):=by
    have he4:=hm.posX
    have hd:1 ≤ r.n a:=hm.lowp.2.1
    let u:= p.pad.f r.D.x a
    let e:=enc (z,u); let w:=enc (h,e); let m:=enc (i,w); let n:=enc (j,m)
    have hL(r s:ℕ) : lb s ≤ lb (enc (r,s)) ∧ lb (enc (r,s)) ≤  2*lb r+lb s+2:=
                  ⟨Quill.rightP r s,measure_pair ..⟩
    have hp:lb u= r.n a+1:= by unfold u; rw [hm.value,lb_shift]
    have h1: lb u ≤ lb e ∧ lb e ≤  2*lb z+lb u+2:=hL z u
    have h2: lb e ≤ lb w ∧ lb w ≤ 2*lb h+lb e+2:=hL h e
    have h3: lb w ≤ lb m ∧ lb m ≤ 2*lb i+lb w+2:=hL i w
    have h4: lb m ≤ lb n ∧ lb n ≤ 2*lb j+lb m+2:=hL j m
    have hc:=lb_le_inc j
    change r.n a  ≤  lb n ∧ lb n  ≤  k*r.n a
    have hz: lb i  ≤  r.e*r.n a:=hm.under0
    unfold wideQ at *
    refine ⟨by omega,?_⟩
    nlinarith [Nat.mul_le_mul_right (r.n a) ht]
lemma award {v A k q f}(ht:100*r.e ≤ k)(hb:r.N ≤ p.limit.f r.D.x q){a i}(he:r.BaseX p a i):
    (r.pen p v A k q f).Rating a i:=by
    have h1:=he.posX; have hh:1 ≤ r.n a:=he.lowp.2.1
    have hz : r.wideQ a 0:=by unfold wideQ; rw [lb_zero]; nlinarith
    exact ⟨he.lowp.2.2.2.trans hb,he.lowp.2.1,he.lowp.2.2.1,r.little p ht he hz hz (Nat.zero_le _),he.onQ,he.clock0,he.cheap⟩
lemma orderly {a t z} (h:r.Allow a t z)(v A k q f):
     (r.pen p v A k q f).Orders a t z:=by
   refine ⟨h.1,fun b=>?_⟩
   let u:=r.D.pulseQ t z b
   change date u=0 ∧ r.D.W (unitK u)+r.n a ≤ _
   rw [show unitK u=cell t from r.D.pulseB ..,r.D.day]; exact ⟨rfl,h.2⟩
lemma targeted {v A k q f}(ht:100*r.e ≤ k)(hb:r.N ≤ p.limit.f r.D.x q) {a i h x m m' y}
    (hz:r.Point p a i h x m m' y):
     (r.pen p v A k q f).Chess a i h (r.ip p a i h) x m m' y:=by
    have he:=hz.baseX
    have h1:=he.posX; have hh:1  ≤  r.n a:=he.lowp.2.1
    have h0:r.wideQ a 0:=by unfold wideQ; rw [lb_zero]; nlinarith
    refine ⟨r.award p ht hb he,?_,hz.hx,hz.hm,hz.hm',hz.hy,hz.spoken,hz.bornD,hz.face,hz.left⟩
    exact ⟨r.little p ht he hz.wid0 h0 (by omega:1 ≤ (5:ℕ)),fun i hi=>r.little p ht he hz.wid0 hz.lid hi,
                        r.orderly p hz.vHead ..,r.orderly p hz.vTail ..⟩
lemma archway {v A k q f}(ht:100*r.e ≤ k)(hb:r.N ≤ p.limit.f r.D.x q) {a i h x y}
    (hz:r.Pond p a i h x y):
     (r.pen p v A k q f).Herd a i x h (r.ip p a i h) y:=by
   induction hz with
   | leaf he hp=> exact .solo (r.targeted p ht hb he) hp
   | born he hp hx hy _ ih=> exact .pair (r.targeted p ht hb he) hp hx hy ih
lemma coronet {v A k q f}(ht:100*r.e ≤ k)(hb:r.N ≤ p.limit.f r.D.x q) {a i x L}
    (hz:r.Flora p a i x L):
    (r.pen p v A k q f).Lane a i x (L.map Prod.snd):=by
    cases hz with
    | abs h=>exact .dry (r.award p ht hb h.1) h.2.1 h.2.2
    | wet h=>exact .born (r.archway p ht hb h)

end
end ConeX
end Cone
end ExactDerandomization.Chime

end

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset Scheme Glass.Rod Dome Cone Cone.ConeX
/-! A visit can apply a pure lamp at its endpoint. The affine suffix
is threaded through its delegation. Saturating in the composition here
means all absolute requests use a fixed polynomial ceiling. -/
lemma sofJ (M:ℕ)(a b:Arch)(x:ℕ):ray0 M (concatJ M a b) x=ray0 M a (ray0 M b x):=by
    have he (p q): min M (p+min M q)=min M (p+q):=by omega
    have hp (p q r): min M (min M p*q+r)=min M (p*q+r):=by
        by_cases h:p ≤ M
        · simp [h]
        by_cases hu:q=0
        · simp [hu]
        rw [min_eq_left (show M ≤ p by omega)]
        have h1:M ≤ M*q+r:=by nlinarith [Nat.one_le_iff_ne_zero.mpr hu]
        have h2:M ≤ p*q+r:=by nlinarith [Nat.one_le_iff_ne_zero.mpr hu]
        rw [min_eq_left h1,min_eq_left h2]
    dsimp only [ray0,concatJ]
    rw [he,hp,mul_comm a.1 (min M _),hp]
    congr 1; ring

namespace Harp
variable (v:Harp)

variable {α}[Wire α]
lemma again (x:Word)(q:Bean)(j:NoteM)(t i:ℕ)(e:ray0 (v.port x) (v.p.shift.f x q) i=t)(p:Pane):
    v.lit x (v.thru x q j) i p=v.lit x j t p:=by simp only [thru,lit,sofJ,e]
end Harp
end ExactDerandomization.Chime

end

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset Scheme Glass.Rod Dome Cone Cone.ConeX

namespace Harp
noncomputable section
variable (p:Harp)
namespace Wick
variable (z:Wick)

namespace Life
variable {p:Harp}{z:Wick}(h:z.Life p) {u:ℕ}(he:z.d.Suite u)(hz:z.d.Heard u)
include h he hz

omit h hz in
private lemma den_good {i}(hs:z.r.BaseX p.p u i) (q): (den0 z u i q).good:=
   ⟨hs.posX,he.well⟩

omit h in
private lemma lower0 {v:ℕ}(hh:z.d.active v)(hs:z.d.W v+z.d.D u  ≤   z.d.W u):z.d.Ears0 v:= by
    have hv:= he.well.1
    exact hz v hh (by omega) (he.descend hs).1
lemma announce {i x f}(hs:z.r.BaseX p.p u i)(hh:x∈z.d.P)(a:ℕ)(hk:z.r.wideQ u a)
      (hf:z.d.echo (z.r.ear p.p u i) x=a)(ha:z.d.r.proper f)(q) :
      (z.den0 u i q).meets p.cueV.start (0,glove f x) (a,glove f x):=by
   let t:=z.r.ear p.p u i; let C:=z.den0 u i q
   have hu:z.d.Ears0 (unitK t):=lower0 he hz (h.stage0.auth t hs.onQ) hs.cheap
   have ht:p.cueV.ask.f z.d.x C.q=t:=by simp [cueV,C,rim0,fillQ,quoteQ,t,ear,keys]
   apply Vase.perform _ (den_good he hs q) _ _ hk
   · change _+_  ≤  _ ∧ _
     change (z.d.l.book (p.cueV.ask.f z.d.x C.q)).w+_  ≤  _ ∧ (z.d.l.book _).t=_
     rw [ht,h.stage0.strut]
     exact ⟨hs.cheap,hs.clock0⟩
   change z.d.talk (p.cueV.ask.f z.d.x C.q) (glove f x) _
   rw [ht,← hf]
   obtain ⟨v,hp⟩:= hu.hum t rfl hs.onQ (le_trans (le_of_eq hs.clock0) (Nat.zero_le _)) x hh
   rw [z.d.identity hp]; exact hp f ha

private lemma emerges {i h0 x y q f m m'} (w:z.r.Point p.p u i h0 x m m' y)
    (hr:z.Ok q)(hw:z.d.r.proper f)
    (hR:z.r.b1 p.p u i h0=true → z.d.W (z.r.s1 p.p u i h0)+ z.r.n u   ≤   z.d.W u ∧
             ∃ e,z.d.talk
                  (quoteQ (z.r.s1 p.p u i h0) (z.r.i1 p.p u i h0) (p.thru z.d.x (stem u i h0) q))
                  (glove f m) (z.state p (p.thru z.d.x (stem u i h0) q) m (some (e,m')) f))
    (hD:z.r.b1 p.p u i h0=false → m=m'):
   (z.den0 u i q).meets p.cueV.play (0,glove f x) (z.state p q x (some (h0,y)) f):=by
   let r:= z.r; let P:=z.d
   let v:=p.cueV; let d:= z.den0 u i q
   let t:=r.h0 p.p u i h0; let e:=r.ip p.p u i h0
   have hg:=den_good he w.baseX q
   let vk:=p.lit z.d.x q y f
   have hl:z.d.r.proper vk.2:=h.sober q hr y w.hy f hw
   have hb:d.bit (enc vk.1):=by
      have hk:lb (enc vk.1)=1:=by cases vu:vk.1 <;> rfl
      have hx := he.well.1; have ha:=w.baseX.posX
      unfold Vase.Den.bit; rw [hk]; change 1  ≤  z.r.e*z.d.D u; nlinarith
   have ht:=w.vHead
   have hp : P.Ears0 (cell t):=lower0 he hz (h.stage0.may _ _ ht.1) ht.2
   obtain ⟨f1,hF⟩:=hp.rate t rfl ⟨e,ht.1⟩
   have hu := hF.canonicalS
   have hQ(b:Bool): (v.probe b).f z.d.x (d.q,h0)=P.pulseQ t e b:=by
           simp only [v,d,cueV,hopX,path0,h.sig]; rfl
   have hv:v.dives.f z.d.x (d.q,h0)=r.b1 p.p u i h0 :=by
           simp only [v,d,cueV,path0]; rfl
   have hc:P.curve t e false m=some x:= (hu.swaps e ht.1 x w.hx true m w.face).2
   let R:= stem u i h0
   have hal:p.lit z.d.x (p.thru z.d.x R q) m' f=vk:=
           p.again z.d.x R q y m' (by rw [ray0,h.peak]; exact w.station) f
   apply v.arrives hg w.wid0 hb (h.announce he hz w.baseX w.hx _ w.wid0 w.spoken hw q) w.bornD
                (y:=glove f m) (z:=glove vk.2 m)
   · intro b
     change (z.d.l.book ((v.probe b).f z.d.x (d.q,h0))).w+_   ≤  _ ∧ (z.d.l.book _).t=_
     rw [hQ,h.stage0.strut]
     change P.W (unitK (P.pulseQ t e b))+_  ≤  _∧ date (P.pulseQ t e b)=0
     rw [P.pulseB]; exact ⟨ht.2,P.day ..⟩
   · have he:=hu.runs e ht.1 x w.hx true f hw
     rw [w.face] at he
     change P.talk ((v.probe true).f z.d.x (d.q,h0)) _ _
     rw [hQ]; exact he
   · have hh:=hu.runs e ht.1 m w.hm false vk.2 hl
     rw [hc] at hh
     change P.talk ((v.probe false).f z.d.x (d.q,h0)) _ _
     rw [hQ]; exact hh
   · intro hh
     obtain ⟨hk,b,hy⟩:= hR (hv.symm.trans hh)
     let V:=r.s1 p.p u i h0; let n:= r.i1 p.p u i h0
     have hw':v.bud.f z.d.x (d.q,h0)=quoteQ V n (p.thru z.d.x R q):=by
             simp only [v,cueV,d,pen0,mapJ,path0,keyp]; rfl
     change ((z.d.l.book (v.bud.f z.d.x (d.q,h0))).w+d.d  ≤   _∧ (z.d.l.book _).t=0)∧
                 P.talk (v.bud.f z.d.x (d.q,h0)) _ _
     rw [hw',h.stage0.bookB]; refine ⟨⟨hk,rfl⟩,?_⟩
     have hX : z.state p (p.thru z.d.x R q) m (some (b,m')) f=(enc vk.1,glove vk.2 m):=by
                dsimp only [state]; rw [hal]
     rw [hX] at hy; exact hy
   intro hh
   have hm:m=m':=hD (hv.symm.trans hh)
   subst m'
   simp only [v,cueV,handle,mapJ,path0,keyp,glove,dec_round]
   change (enc (p.lit z.d.x (p.thru z.d.x R q) m f).1,_)=_
   rw [hal]
set_option maxHeartbeats 800000 in
theorem offers {q i x n f} (hs:z.Ok q)(hh:z.r.Flora p.p u i x n)(ha:z.d.r.proper f)
     (hm:∀ v,z.d.active v→z.d.W v < z.d.W u→z.d.won v 0→z.Veil p v):
   (z.den0 u i q).meets p.cueV.play (0,glove f x) (z.state p q x n f):=by
    cases hh with
    | abs h0=>
      obtain ⟨h1,h2,h3⟩:=h0
      have hp:=den_good he h1 q
      exact Vase.failed _ (announce h he hz h1 h2 0 (Vase.Den.bit0 _ hp) h3 ha q)
    | wet h0=>
      rename_i hi0 hi1
      cases h0 with
      | leaf hA hD=>
        exact emerges h he hz hA hs ha (fun hm=>by rw [hD] at hm; contradiction) (fun _=>rfl)
      | @born a i h3 e x j l y hA hB hC hD h0=>
        refine emerges h he hz hA hs ha ?_ (fun h=>by rw [hB] at h; contradiction)
        intro _
        refine ⟨hC,e,?_⟩
        let m:=z.r.s1 p.p u i hi0
        have hF:z.d.active m:=by cases h0 with
                         | leaf h1 h2=> exact h1.baseX.lowp.1
                         | born h1 h2 _ _ _=> exact h1.baseX.lowp.1
        have hN:z.d.W m < z.d.W u:=by have hl : z.d.W m+z.d.D u  ≤  z.d.W u:=hC; have:=he.well.1; omega
        apply hm m hF hN (he.descend hC).1 _ _ _ j _ (.wet h0) f ha
        change _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
        unfold thru concatJ ray0
        rw [h.peak]
        exact ⟨hs.1, min_le_left .., min_le_left ..⟩

/- entering via authorized control branch: use for visit-ops Units. -/

lemma veiled (hm:∀ v,z.d.active v→z.d.W v < z.d.W u→z.d.won v 0→z.Veil p v)
     (hl:Vase.Den.charge (z.den0 u 0 ((0,0),0))  ≤  z.d.slope)
     (hx:∀ i q,z.Ok q→ z.r.BaseX p.p u i→quoteQ u i q ≤ z.d.F.limit)
     (hc:∀ i q,z.Ok q→ z.r.BaseX p.p u i→ ∀ v w,(z.den0 u i q).meets p.cueV.play v w→
                          (z.den0 u i q).meets z.d.l.P v w):z.Veil p u:=by
     intro i q hv x n f a ht
     have hr : z.r.BaseX p.p u i:=by
        cases f with
        | abs h=>exact h.1
        | wet h=>cases h with
             | leaf h1 _=>exact h1.baseX
             | born h1 _ _ _ _=>exact h1.baseX
     have ht:= offers h he hz hv f ht hm
     have hz0 :1  ≤  Vase.Den.charge (z.den0 u i q):=by
        change 1 ≤ 10*z.r.e; have hr := hr.posX; omega
     exact he.hired _ _ (hx i q hv hr) hz0 hl (hc i q hv hr _ _ ht)
end Life
end Wick
end
end Harp
end ExactDerandomization.Chime

end

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset Scheme Glass.Rod Dome Cone Cone.ConeX _root_.OAI.ExactDerandomization.Sub
noncomputable section

namespace Ember
variable (e:Ember)
namespace Bridge
variable {e:Ember}{t:ℕ}(h:e.Bridge t)(p:e.Trust)
include h p

lemma grove {b:Pane}{i x:ℕ}(hi:x∈e.D.P)(hp:i < e.slots):
                       (e.q t b).Lane (e.q t b).child i x (e.fav x i):=by
   rw [show (e.q t b).child=e.a from h.anointed]
   exact e.r.coronet e.p p.inner h.roomQ (p.plan x hi i hp)

end Bridge
end Ember

end
end ExactDerandomization.Chime

end

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset Scheme Glass.Rod Dome Cone Cone.ConeX _root_.OAI.ExactDerandomization.Sub Plaza
noncomputable section

namespace Ember
variable (e:Ember)
namespace Quilt
variable {e:Ember}(h:e.Quilt)
include h
private lemma lotc(b:Pane):
     let z:=e.q 0 b
     z.Suite e.fav∧ z.H=0∧ z.Stringent (sealG z):=by
   let z:=e.q 0 b
   have h1:z.H=0:=h.level0
   have h2:sealG z=0:=h.scent0
   have hz:z.Stringent (sealG z):=by
       unfold Quill.Stringent; rw [h1,h2]
       rw [lb_zero]; have he:=h.h.skeleton
       change _ ≤ _∧_ ≤  e.k*_; omega
   refine ⟨⟨fun a ha i hi=>⟨h.p.grove h.h ha (show i<e.slots by
       change i<e.R.ports.f e.D.x (e.Q 0) at hi; rw [h.p.slotm] at hi; exact hi),?_⟩⟩,h1,hz⟩
   have hu:z.b.ports.f z.x0 z.q=e.slots:= h.p.slotm
   have hh (j:ℕ) (ht:j<z.H): False:=by omega
   have hb:i<e.slots:=hi.trans_le hu.le
   have hp:z.Gown i a:= ⟨h.h.boundp i hb,hi,fun j hj=>(hh j hj).elim,fun j hj=>(hh j hj).elim,by
             unfold Quill.scent; rw [h1]; exact hz⟩
   exact hp

theorem quilted :∃ l:ℕ→ List Gem,∀ b:Pane,∀ hb:e.D.r.proper b,
             (e.pie l b).Licence (h.p.lit h.h b hb):=by
   obtain ⟨h1,h2,hz⟩:=h.lotc clearG
   let z:=e.q 0 clearG; have hs:z.Tidy:=h.p.lit h.h _ e.D.cleared
   classical
   have hx(i:ℕ):∃ l,i∈e.D.P → z.Wheel hs e.fav (sealG z) i l:=by
       by_cases he:i∈e.D.P
       · obtain ⟨l,h0⟩:=z.beat hs h1 hz he; exact ⟨l,fun _=>h0⟩
       exact ⟨[],fun h=> (he h).elim⟩
   choose l hl using hx
   exact ⟨l,fun b hb=>⟨(h.lotc b).2.1,(h.lotc b).2.2,(h.lotc b).1,fun i hi=>z.past (hl i hi) (w:=Dome.glove b)
                         (show (z.gloved (Dome.glove b)).Tidy from h.p.lit h.h b hb)⟩⟩
end Quilt

variable (l:ℕ→List Gem)
open scoped Classical
namespace Mouth
variable {e l h}(s:Mouth e l h)
include s
lemma disp {b k i j a c}: e.valueOf l k i j b a=some c ↔ pathOp e l b k i j a c :=by
   let d:=e.pie l clearG
   have hz:=s.fitL clearG e.D.cleared
   have hm:∀ u,pathOp e l b k i j a u → pathOp e l b k i j a c → u=c:=by
      intro u hu hc
      cases b
      · exact (d.back0 hu hc).1
      exact (hz.agree hu hc).1
   unfold valueOf; split
   · next e0=>
     obtain hu:=Classical.choose_spec e0
     constructor
     · intro v; rwa [← Option.some.inj v]
     exact fun hk=>congrArg some (hm _ hu hk)
   next e0=>exact ⟨fun v=>by contradiction,fun h=> (e0 ⟨_,h⟩).elim⟩
lemma sole {b k i j a z} (hp:Deck.atpred (pathOp e l b k i j a) z):
    z=e.valueOf l k i j b a:=by
   have hh (w):z=some w↔_:= (hp w).symm.trans s.disp.symm
   cases e1:z <;> cases e2:e.valueOf l k i j b a <;> grind

lemma pointIn {b k i j a c}(he:pathOp e l b k i j a c):
      c∈e.D.P ∧ a∈e.D.P :=by
   have hz:=s.fitL clearG e.D.cleared
   let d:=e.pie l clearG
   have hh {u v}: d.takes k i j u v → u∈d.dom := by exact fun ha=> ((hz.traceL ha.1).1 (Deck.rimmem ha.2.2).1).1
   cases b
   · change d.takes .. at he; exact ⟨hh he,he.1⟩
   change d.takes .. at he; exact ⟨he.1,hh he⟩

omit s in
lemma exchange0 {k i j a c} (b:Bool):pathOp e l b k i j a c ↔ pathOp e l (!b) k i j c a:=by cases b <;> rfl
lemma unique0 {k i j a c x y} (h1:e.valueOf l k i j true a=some c)(he:e.valueOf l k i x true a= some y):
    x=j:=by
   have hz:=s.fitL clearG e.D.cleared
   exact (hz.agree (s.disp.1 he) (s.disp.1 h1)).2

theorem clearsWay (k:ℕ)(i:ℕ) (hi:i< e.slots)(r:ℕ)(b:Bool){a f} (he:a∈e.D.P)(hf:e.D.r.proper f) :
    Lot.Mane e.D.l (stepC e.A) ⟨e.D.W e.u,0⟩ 1 (e.Q 0) (cutWay e.p e.R e.D.s e.A k i r b)
                      (0,glove f a) (AtM (e.valueOf l k i r b a) f a):=by
   let d:=e.pie l f
   have hz:= s.fitL f hf
   have hk : stepC e.A=d.u.p.price:= rfl
   have hw : d.u.B=⟨e.D.W e.u,0⟩ := e.D.s.born ..
   cases b
   · obtain ⟨v,ht,hq⟩:=d.beam (k:=k) (r:=r) (i:=i) _ hz he
     have he' : v=e.valueOf l k i r false a:=s.sole (b:=false) ht
     rw [← he']
     change Lot.Mane e.D.l d.u.p.price _ _ _ _ _ _
     rw [←hw]
     cases v <;> exact hq
   obtain ⟨v,ht,hq⟩:=d.era (k:=k) (r:=r) (i:=i) _ hz he (lt_of_lt_of_eq hi h.p.slotm.symm)
   have he' : v=e.valueOf l k i r true a:=s.sole (b:=true) ht
   rw [← he']
   change Lot.Mane e.D.l d.u.p.price _ _ _ _ _ _
   rw [←hw]
   cases v <;> exact hq
end Mouth
end Ember
end
end ExactDerandomization.Chime

end

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset Scheme Glass.Rod Dome Cone Cone.ConeX _root_.OAI.ExactDerandomization.Sub Plaza
open Analysis
noncomputable section
namespace Ember

variable {e:Ember}
namespace Forest
variable (v:Forest e)

namespace Archive
variable {v:Forest e}(h:v.Archive)
include h
lemma stage0 {t}(ht:t ≤  v.H)(i x b)(hx:x∈ e.D.P)(hi:i < e.slots):
       let q:=e.q t b
       q.scent i x=(2^t)+v.teaN t (hole x i) := by
   let q:=e.q t b
   have hh:q.H=t+1:=h.crest t ht
   have he:= (h.safe i hi x hx).2
   have hu : Checked (v.w x i) (v.F x i) t:=⟨he.1,fun j hj=> he.2 j (hj.trans ht)⟩
   have hr : q.chainR i x (t+1)= mesh (rakeword (v.w x i) t) :=
                         chaints (fun j hj=> (h.lamp t ht i hi j hj).2.2.2 x hx)
   change e.R.clockG.f e.D.x (e.Q t,q.chainR i x q.H)=_
   rw [hh,hr,h.seals]
   simp only [padValue,cutcorrect e.D.x hu,h.lit t ht,teaN,hole,dec_round,tagsA]

lemma gears {t}(ht:t ≤ v.H){b}(hb:e.D.r.proper b):
                  (e.q t b).Suite e.fav:= by
   let q:=e.q t b
   have ht0:=h.p t ht; have hk:q.Tidy:= ht0.lit h.h b hb
   refine ⟨fun i hi j hj=> ?_⟩
   have hx:i∈e.D.P:=hi
   have hm:j<e.slots:=lt_of_lt_of_eq hj ht0.slotm
   have hh:q.H=t+1:=h.crest t ht
   refine ⟨ht0.grove h.h hx hm, ⟨h.h.boundp _ hm,hj,?_,?_,?_⟩⟩
   · intro l hl
     change l<q.H at hl
     have hz:l ≤ t:=by omega
     change lb (e.D.echo (v.q t j l) i)  ≤ e.k
     rw [(h.lamp t ht j hm l hz).2.2.2 i hx]
     apply le_trans (lb_mono (slate_le _ (safe_d (h.safe j hm i hx).2 (by omega)))) h.space
   · intro l hl; change l<q.H at hl; have hz:l ≤ t:=by omega
     have hp:q.B= ⟨e.D.W e.u,t⟩ := e.D.s.born ..
     obtain ⟨h1,h2,h3,h4⟩:= h.lamp t ht j hm l hz
     change _+_ ≤ q.B.t+_∧_+1 ≤ q.B.w ∧_
     rw [hp]; refine ⟨?_,h3,h1⟩
     change l+date (v.q t j l)  ≤  t+_; omega
   change q.Stringent (q.scent j i)
   rw [h.stage0 ht _ i _ hx hm]
   exact stringentQ hk hh (min_le_left ..)

omit h in
lemma unsealed {i c:ℕ}(hi:i∈ S e c):
   let a:History:=dec i
   a.1∈e.D.P ∧ a.2 < e.slots ∧ i=enc a∧ e.fav a.1 a.2=some c := by
    obtain ⟨j,hj,rfl⟩:=mem_image.1 hi
    dsimp only; rw [dec_round]
    obtain ⟨ha,hb⟩:=mem_filter.1 hj; obtain ⟨hz,hv⟩:=mem_product.1 ha
    exact ⟨hz,mem_range.1 hv,rfl,hb⟩

lemma estimated (c:ℕ):Checked (v.scoreTape c) (v.scoreRank c) v.H:=by
    let X:=S e c
    have hk(i:ℕ)(hi:i∈X):0  ≤  v.V0 i∧Checked
                            (v.w (token i).1 (token i).2) (v.V0 i) v.H :=
          h.safe _ ((unsealed (e := e)) hi).2.1 _ ((unsealed (e := e)) hi).1
    have hp: |v.scoreRank c| ≤ 1:= show |v.scoreRank c|  ≤  1 from by
       rw [abs_of_nonneg (rank_nn ..)]; exact rank_le (by norm_num) (fun i hi=>(abs_le.1 (hk i hi).2.1).2)
    refine ⟨hp,fun t ht=>?_⟩
    have he : |((rankN X (v.teaN t) v.k):ℝ)- 2^t*scoreRank v c| ≤ 2:=by
       rw [rankN_v,scoreRank,← scaled_rank (by positivity)]; apply rank_lip (by norm_num)
       intro i hi; obtain ⟨h1,h2,h3⟩:=hk i hi
       exact tag_est h1 ⟨h2,fun l hl=> h3 l (hl.trans ht)⟩
    unfold scoreTape; push_cast; exact he

lemma counted {t}(ht:t ≤ v.H){c o b}{l:List Gem}{hp:(e.q t b).Tidy}
       (_:c∈e.D.P)(_:o ≤ (2:ℕ)^t)(hz:(e.q t b).Wheel hp e.fav (2^t+o) c l) :
    tinc (S e c) (v.teaN t) o=l.length:=by
   classical
   let U:=(S e c).filter (fun i=> teaN v t i =o)
   let f(i:ℕ):Gem:=pledge (token i).1 (token i).2
   have he:l.toFinset=U.image f:=by
      ext w; rw [List.mem_toFinset,hz.members]; constructor
      · rintro ⟨a,ha,i,hm,hq,hx,hy⟩
        have h1:i<e.slots:=lt_of_lt_of_eq hm (h.p t ht).slotm
        have hu : hole a i∈S e c:=mem_image.2 ⟨(a,i),mem_filter.2
                                      ⟨mem_product.2 ⟨ha,mem_range.2 h1⟩,hx⟩,rfl⟩
        have he:teaN v t (hole a i)=o:=by
             rw [h.stage0 ht _ _ _ ha h1] at hy; omega
        exact mem_image.2 ⟨hole a i,mem_filter.2 ⟨hu,he⟩,by rw [hq]; simp only [f,token,hole,dec_round]; rfl⟩
      rintro hh; obtain ⟨i,he,rfl⟩:=mem_image.1 hh
      obtain ⟨ha,hb⟩:=mem_filter.1 he
      obtain ⟨hf,hg,hk,hL⟩:=(unsealed (e := e)) ha
      have hz' : i=hole (token i).1 (token i).2:=hk
      exact ⟨(token i).1,hf,(token i).2,lt_of_lt_of_eq hg (h.p t ht).slotm.symm,
             rfl,hL,by rw [h.stage0 ht (token i).2 (token i).1 b hf hg,← hz',hb]⟩
   have hp:(U.image f).card= U.card:=card_image_iff.2 fun i hi j hj hh=>by
      have hu:= pledge_eq.1 hh
      have hk : token i=token j :=Prod.ext hu.1 hu.2
      apply Eq.trans ((unsealed (e := e)) (mem_filter.1 hi).1).2.2.1
      change enc (token i)=j; rw [hk]; exact ((unsealed (e := e)) (mem_filter.1 hj).1).2.2.1.symm
   change U.card=l.length
   rw [← hp, ← he,List.toFinset_card_of_nodup hz.unique]

end Archive

namespace Archive
variable {v:Forest e}(h:v.Archive)
include h
lemma digit {t}(ht:t ≤ v.H){x}(hx:x∈e.D.P){b}(hb:e.D.r.proper b):
       Lot.Mane e.D.l v.Bcost ⟨e.D.W e.u,t⟩ 1 (e.Q t) (trackG e.p e.R e.D.s e.A v.topk v.k) (0,glove b x)
                        (codeQ (v.scoreTape x t),glove b x):=by
   classical
   let q:=e.q t b
   have h1:q.H=t+1:=h.crest t ht; have h2:=h.gears ht hb; have hp:q.Tidy:=(h.p t ht).lit h.h b hb
   have hs(i:ℕ)(hi:i ≤ (2:ℕ)^t):q.Stringent (2^t+i):=stringentQ hp h1 hi
   have he(i:ℕ):∃ l,i ≤ (2:ℕ)^t→q.Wheel hp e.fav (2^t+i) x l:=by
       by_cases hk:i ≤ (2:ℕ)^t
       · obtain ⟨l,h⟩:=q.beat hp h2 (hs i hk) hx; exact ⟨l,fun _=>h⟩
       exact ⟨[],fun h=> (hk h).elim⟩
   choose l hl using he
   let f:Isle:=⟨q,e.fav,l,x,S e x,v.teaN t,v.topk,v.k⟩
   have hc:f.P=(2:ℕ)^t:= h.lit t ht
   have hk:f.Wrap hp:=by
       refine ⟨hx,fun i hi=>?_,fun i hi=> by change q.Stringent (f.P+i); rw [hc]; exact hs i (hi.trans hc.le),fun i hi hz=>?_ ,fun i hi=>?_⟩
       · change q.Wheel hp e.fav (f.P+i) x (l i)
         rw [hc]; exact hl i (hi.trans hc.le)
       · exact h.counted ht hx (hi.trans hc.le) (hl i (hi.trans hc.le))
       exact le_trans (min_le_left ..) hc.ge
   have hb0:q.B=⟨e.D.W e.u,t⟩:= e.D.s.born ..
   rw [← hb0]
   have hp0 : v.Bcost=f.pay:=by unfold Bcost Isle.pay Isle.pay1 Isle.speed; change _=e.A*(2*e.A+40)+3*(v.k+50)+3*(v.k+50); omega
   rw [hp0]; exact hk.cash

lemma fullplan {i}(hi:i∈e.D.P):
     (e.D.orch e.u i e.slotv).loud (powder v.Bcost) v.H 0 v.engine (v.scoreRank i) (v.scoreTape i):=by
   rintro a ⟨b,hb,rfl⟩
   let p:Port:=(e.D.orch e.u i e.slotv).seat (glove b i)
   have hg:p.OK:=h.h.supply.pit hi (hole e.u e.slotv) _ ⟨_,hb,rfl⟩
   have he:100 ≤  v.Bcost:=by unfold Bcost; omega
   apply lifting hg he
   · intro t ht
     have hp:=h.digit ht hi hb
     change Lot.Mane _ _ _ (e.D.D e.u) _ _ _ _
     rw [h.h.face]
     exact hp
   · have hp:=h.estimated i; simpa only [Fret.massB,Nat.zero_mul,pow_zero,div_one] using hp

end Archive
end Forest
end Ember
end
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

lemma box_mono : Monotone box := by
   intro a b e; unfold box; gcongr; linarith

lemma exp_big (n : ℕ) : n+1≤2^n := by
   induction n with
   | zero=>simp
   | succ n ih=> rw [pow_succ]; omega
lemma gapD_mono {L} : Antitone (gapD L) := by
   intro i j h; unfold gapD
   exact Nat.pow_le_pow_right (by omega) (by omega)

end
end ExactDerandomization.Est

end

section

namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

namespace Stair

variable (s : Stair)
lemma under (k i) : s.yoke k i ≤ s.reach k i := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i=>
    rw [yoke]; unfold reach
    have he : s.gap (i+1) ≤ s.gap i := gapD_mono (show i≤ i+1 by omega)
    omega

lemma union_sum (i k : ℕ) (f : ℕ→ℝ) :
    ∑ j∈range (s.yoke k i),f j + ∑ j∈s.layers k i,f j =
        ∑ j∈range (s.yoke k (i+1)),f j := by
   change _ + ∑ j∈Ico (s.yoke k i) (s.reach k i),f j= ∑ j∈range (s.reach k i), f j
   rw [sum_Ico_eq_sub f (s.under k i)]; ring

end Stair
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

namespace Flame
variable {n : ℕ} [Fact n.Prime]
variable (f : Flame n)

lemma prefix0 (s d u x y) : f.prefixR s d 0 u x y=0 := by simp [prefixR,first, Stair.yoke]
lemma next (s d i u x y) :
    f.prefixR s d i u x y+f.portion s d i u x y=f.prefixR s d (i+1) u x y := by
   unfold prefixR portion
   let p (j : ℕ) (t:Ray) := ∑ m ∈ range (s.yoke t.1 j),(f.lines (t:Ray)).pick s d m u x y
   have H (t:Ray) : p i t+(f.lines t).waveR s d t.1 i u x y = p (i+1) t :=
      s.union_sum i _ _
   have he : f.first i x y + (if i=0 then f.base x y else 0)=f.first (i+1) x y := by
      unfold first; by_cases hi:i=0 <;> simp [hi]
   have ht := sum_congr rfl (s₁:=f.rays) fun t _=> H t
   rw [sum_add_distrib] at ht
   change ∑ t∈f.rays,p i t+f.first i x y+(∑ t∈f.rays,_ +_) =
                ∑ t∈f.rays,p (i+1) t+ _
   linarith

end Flame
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

namespace Quest
variable (p:Quest)

lemma ampl {s : Scene n} {M} (h : p.ready s M) : p.i≤p.a+pad s.P := by
   obtain ⟨-,-,-,-,-,ht⟩:=h
   cases he:p.tag <;> rw [he] at ht <;>
     first | exact ht | exact ht.1 | (obtain rfl':= show p.i=p.a from ht.1; omega)

end Quest

end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset
variable {n : ℕ} [Fact n.Prime]

namespace Tonic
variable {p : Const} (u : Tonic p)
lemma fee {q:Quest} {s:Scene n} (hv:Tonic s.P) {M} (h:q.ready s M) :
    TS q.tag.theta hv.R (q.trio s) :=
    hv.entry q.tag q.i q.a q.main q.two (q.ampl h)
end Tonic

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

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Stage
noncomputable section
open Hie Est At Analysis Buf Net Finset

variable {q w h n : ℕ} [Fact n.Prime]
namespace Matter
variable (m : Matter q w h n) {p : m.w0.Proof}

lemma reachesB : m.view.ready m.s m.top := by
   unfold view Peek.ready prizep
   refine ⟨le_rfl, le_rfl, ?_, trivial⟩
   unfold s Wares.ceiling top
   dsimp only
   omega

lemma origin (h:m.P.Space) : m.i∈m.d.S :=
   Prize.reach n m.s.H m.B (m.P.mem_first h m.x)
end Matter

end
end ExactDerandomization.Stage

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_FiniteFieldPrograms
attribute [-instance] _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0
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
open Relay Counter Stage Hie
variable {q w h:ℕ}

namespace Rock
variable (p:Rock q w h)
lemma nf (x:Word): p.w.p.M<p.n x ∧ 2^(p.w.ceiling (p.B x))≤ p.n x:=by
    have he:p.lamp x < p.n x:=(Prime.last_prime x (p.lamp x) (by unfold lamp; positivity)).2.1
    unfold lamp at he; constructor <;> first|exact le_trans (Nat.le_add_left _ _) he|exact (Nat.le_add_right _ _).trans he.le
lemma prompts (e:p.w.Proof) (h:6≤p.pad) (ht:e.T.bank ≤ Est.box p.pad) (x:Word) :
      (p.matter0 x).ready e := by
    have hp:p.pad≤p.B x:=by unfold B; omega
    exact ⟨h.trans hp, (below (p.P.size x)).le.trans (Nat.pow_le_pow_right Nat.zero_lt_two (by change lb (p.P.size x) ≤ p.B x; unfold B; omega)),
           ht.trans (Est.box_mono hp), (p.nf x).1,(p.nf x).2⟩

end Rock
end ExactDerandomization.Grain

end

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

set_option synthInstance.maxSize 4096

namespace ExactDerandomization.Grain
open Relay Counter Stage Est Analysis Hie Finset
namespace Rock
variable {q w h:ℕ}(p:Rock q w h)
noncomputable section

lemma camps (x) : p.camp x=(p.matter0 x).i:=by
   let z:=p.matter0 x
   have he (n): z.s.H.child z.x0 n=p.w.p.M^n*p.P.first x:=by
       induction n with
       | zero=> change p.P.first x=_; simp
       | succ n ih=> rw [Prize.child,ih]
                     unfold radix; change _+p.w.p.M*_=_
                     ring
   exact (he _).symm
lemma campK {α} [Wire α]:Kn (fun x (_:α)=>p.camp x):=by
   let k:=p.w.p.M
   have hf:Kn (fun x (_:α)=>(k)^p.B x):=by
      convert (Kn.cap (p.exprKn 0 k) (Kn.fix k) p.BKn) using 1
      all_goals try with_reducible_and_instances rfl
      ext x a; symm; apply min_eq_right
      rw [linE,Nat.zero_add,pow_mul]
      have hh:= growing k
      gcongr; omega
   exact hf.times (Kn.word _ p.P.eFirst)

end
end Rock
end ExactDerandomization.Grain

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorInstructions
attribute [-simp] _root_.OAI.ExactDerandomization.SiteX.Line.rolfe _root_.OAI.ExactDerandomization.SiteX.Line.rolff _root_.OAI.ExactDerandomization.Terrain.Stone.D _root_.OAI.ExactDerandomization.Terrain.Stone.W _root_.OAI.ExactDerandomization.Terrain.Stone.roleR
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
lemma gap_step {n i:ℕ} (h:i+1<L n):gap n i=2*gap n (i+1):=by
   unfold gap; rw [show L n-1-i=L n-1-(i+1)+1 by omega,pow_succ]; omega
lemma oldpay {n i a b:ℕ} (he:i+1<L n)(ha:Brole a)(hb:Brole b):
    weight n b i+slackT n a (i+1) ≤ weight n a (i+1):=by
    have he1:= (weights n b i).2; have he2:= (weights n a (i+1)).2
    unfold slackT at *; rw [ite_eq_left ha] at *; rw [ite_eq_left hb,gap_step he] at he1
    unfold Brole at *
    have hp:64-a+1 ≤  (64-b)*2:=by omega
    nlinarith [Nat.mul_le_mul_right (gap n (i+1)) hp]
lemma renewal {n i a b m j:ℕ}(he:m+slackT n a i ≤ n):
    weight m b j+slackT n a i  ≤  weight n a i:=by
    have h1:=(weights n a i).2
    have h2:=(weights m b j).2
    have h3:=Nat.mul_le_mul_right (slackT n a i) (show 64-a ≤ 64 by omega)
    omega
lemma endbirth {n i a b:ℕ}(h:i+1=L n)(ha:Brole a)(hb:¬Brole b)(ht:b ≤ 64):
    slackT n a i=1∧ weight n a i+1 ≤ weight n b 0:=by
   have hk:slackT n a i=1:=by unfold slackT gap; rw [ite_eq_left ha,h.symm]; simp
   have hc:slackT n b 0=1:=ite_eq_right hb
   have hp:= sooner (k:=0) (hk.trans hc.symm)
                    (show a<b by unfold Brole at *; omega) ht
   rw [hc] at hp; exact ⟨hk,hp⟩

end Age
end ExactDerandomization.Helix

end

section

namespace ExactDerandomization.Helix
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage

namespace Foil
lemma copyR {p:Scout}(h:faceR p):bitR (claim p)=p:=by
     obtain ⟨a,b,c,w⟩:=p
     change b<5∧(b≠0∨c=0) at h
     rcases h with ⟨hp,h⟩; interval_cases b <;> simp [claim,bitR,aspect,shaped] ; grind
lemma copyV {p:Scout}(h:faceV p):bitV (gaze p)=p:=by
     simp only [gaze,bitV]; unfold faceV at h
     split <;> simp_all
     all_goals grind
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

lemma TKn (v:Tags){α}[Wire α]:Kn (fun x (_:α)=>T r v x):=
   ((Kn.fix _).times (((Kn.fix 128).times (Mk r).succ).succ)).add (Kn.fix _)

section
variable {α}[Wire α]
lemma waxK(v):Kn (fun x (_:α)=> wax r v x):= by
   have hp:= roofK r.w (r.BKn (α:=α))
   exact Kn.wash.comp ((Kn.fix ((16,true):ℕ×Bool)).tuple ((hp.tuple hp).tuple
                   ((((Kn.fix _).times (Mk r)).tuple (upclock r v.e)).tuple (Print.pagesK r.nKn))))
end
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
section
variable {α} [Wire α]
lemma billK:Kn (fun x (_:α)=> billQ r v x):=by
   have hp:= upclock r v.e (α:=α)
   have hA:=r.nKn (α:=α)
   have hf := Kn.wash.comp (hp.tuple ((hA.tuple hA).tuple (waxK r v)))
   exact ((Kn.wash.comp ((Kn.fix (α:=α) (32:ℕ)).tuple hp)).add hf).add (Kn.fix _)
lemma fRockK:Kn (fun x (_:α)=>fRock r v x):=by
   have hp:= Kn.wash.comp ((Kn.wash.comp ((maxK r (α:=α)).tuple (billK r v))).tuple (TKn r v))
   have he:=r.nKn (α:=α)
   have hs:= Rod.fFun he
   have hz:= Kn.wash.comp (he.tuple (hs.tuple ((Rod.mFun he).tuple (Rod.qFun he))))
   exact hp.add hz
end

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
lemma chask (x P a i b) (hq:(stageC r v x P).active a)(h:lb i  ≤  v.e*Age.D a)
     (he: (wick r v x P).Ok b):Harp.quoteQ a i b  ≤  (stageC r v x P).F.limit:=by
   obtain ⟨h1,h2,h3⟩:=he
   apply launch r v _ P a _ _ hq _ (Nat.zero_le _)
   have ht:= Orchestra r v x P a i hq h
   let K:=pigmentA r x
   have hz: enc (i,b) ≤ enc (qlim r v x,(K.peak,K.peak),wax r v x):=
                          bead_mono ht (bead_mono (bead_mono h2 h3) h1)
   apply hz.trans; unfold billQ; dsimp only [K]; omega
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

lemma tints (x:Word)(a:Part)(he:(pigmentA r x).proper a.2): (pigmentA r x).proper (ray r x a).2:=by
    rcases a with ⟨⟨⟨⟨m,b⟩,⟨k,j⟩,⟨L,n⟩,s⟩,i⟩, t⟩
    simp only [ray]
    by_cases h:m<4
    · simp only [ite_eq_left h]
      have ht := (pigmentA r x).stay b i he
      cases denote m
      · exact ht.1
      · exact ht.2.1
      · exact ht.2.2.1
      exact ht.2.2.2
    rw [ite_eq_right h]
    split <;> exact he
lemma life (x:Word)(P:Cog)(p:Cone)(he:2  ≤  v.slope):Harp.Wick.Life (harp r v p) (wick r v x P) := by
   refine ⟨scenic _ _ _ _ he,rfl,rfl,fun q h u _ a z=>?_⟩
   exact tints r x ((dec q.2,ray0 (r.n x) q.1 u),a) z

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
lemma parse {a}(he:u.D.active a)(ha:a≠0):
       (∃ p s i j x, a=u.rowL p s i j x) ∨ ∃ p s i j x,a=u.vecL p s i j x:=by
   obtain ⟨hk,hA⟩:= (((auth (u := u)) _).1 he).resolve_left ha
   generalize hm : (dec a:Crt)=v at *
   obtain ⟨r,⟨c,e⟩,s,b⟩:=v
   have hv :Print.publish u.n b=true:= hk.1
   change decide _=_ at hv
   obtain ⟨hz,hB⟩:= of_decide_eq_true hv
   obtain ⟨x,hi⟩:= Print.fill _ hz
   have hh:enc (Print.issued x)=b:=by rw [hi,hB]
   rw [←hA]
   rcases hk.2.2.2 with ⟨hj,_⟩|⟨hj,_⟩
   · refine Or.inl ⟨claim s,c,r,e,x,?_⟩
     unfold rowL clr; rw [copyR (show faceR s from hj.1),hh]
   refine Or.inr ⟨gaze s,c,r,e,x,?_⟩
   unfold vecL clr; rw [copyV (show faceV s from hj.1),hh]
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

lemma chamber {a}(he:u.D.active a)(hu:u.D.Heard a)(hz:∀ b,u.D.active b→u.D.W b< u.D.W a→
                                                         u.D.won b 0→u.wick0.Veil u.torch b):
      u.wick0.Veil u.torch a:=by
   let p:=u.torch; let r:=u.D; let s:=u.wick0
   have hS : Harp.Wick.Life p s:= Helix.Torch.life _ _ _ _ _ (by have:=h0.above6; omega)
   have hD:= h0.rent he
   apply Harp.Wick.Life.veiled hS hD hu hz
   · exact (le_max_right ..).trans h0.slopeX
   · intro i q hm hA
     exact chask _ u.v u.x u.prog a i q he hA.under0 hm
   intro i q h6 hB x y hy
   have hh:unitK (Harp.quoteQ a i q)=a:=bellU ..
   apply (Line.Chart.assigned (u := u)) he hh
   have hb := hB.tokenpoint
   change decide ((uphold a).1=2∨_) = true at hb
   replace hb:=of_decide_eq_true hb
   have hp0 :a≠0:=by
      intro hp; subst a

      have H : (uphold 0).1=0:=rfl
      grind
   unfold who; rw [hh,ite_eq_right hp0]
   unfold codeRank; rw [ite_eq_right (by omega),ite_eq_left hb]; exact hy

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

end Front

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
namespace MintV
lemma shore (p:MintV)(m i:ℕ): p.shellQ m (i+1)=p.roofX (gap m i):=by simp [shellQ]
lemma shorn (p:MintV)(m i:ℕ) (h:i<Age.L m): p.shellQ m i=p.roofX (2*gap m i):=by
   cases i with
   | zero=>rfl
   | succ i=>simp only [p.shore,gap_step h]
lemma fluc (p:MintV){d:ℕ}(h:p.fine)(hp:1  ≤  d):16  ≤  p.roofX d:=by
    have he: 4 ≤ p.sealR*d:=by have:=h.1; nlinarith
    calc
      (16:ℝ)  ≤  2^(4:ℕ):=by norm_num
      _  ≤  _ := pow_le_pow_right₀ (by norm_num) he
lemma decor (p:MintV){m i:ℕ}(h:p.fine)(hi:i<Age.L m)(v:At.Pt)
    (he: ht v  ≤  massB p.tokenH (gap m i)):
    ht v+p.shellQ m (i+1)  ≤  p.shellQ m i:=by
   let d:=gap m i
   rw [p.shore,p.shorn m i hi]
   have hp:= p.fluc h (d:=d) (gap_pos ..)
   have hu:ht v ≤  p.roofX d:=he.trans (mass_mono h.2 _)
   change ht v + p.roofX d  ≤  p.roofX (2*d)
   have hx:p.roofX (2*d)=p.roofX d*p.roofX d:=by unfold roofX massB; rw [←pow_add]; congr 1; ring
   rw [hx]; nlinarith
end MintV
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
lemma n0 {i:ℕ}(hx:i∈ v.S0):i∈u.D.P:= mem_range.2 ((encs e hu (mem_filter.1 hx).1).trans (by change u.n < u.n+1; omega))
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

lemma pointerot (a b:ℕ):pointer (v.c a 0) b=v.c b 0:=by
   unfold c rowL clr pointer; rw [Wire.eq]
@[simp] lemma awayT (a i o t b): gob b u.x (post (v.c a 0) o i t)=v.c b 0:=by
   rw [gob,bellU,v.pointerot]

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

namespace Mantle
variable {v:Fabric u}{κ:ℕ}(h0:Mantle v κ)
include h0
lemma ties {unitα a l α:ℕ} (ha:¬Brole a) (he:a<unitα)(hl:unitα  ≤ 64)(b:Bool){f M o x z}
   (hg:Producer.Quote f u
            (CageQ.mk (v.c l 0) (v.c a 0) z v.Rslots) M o x)
   (hp:u.D.Suite (v.c unitα 0))(hh:u.D.Heard (v.c unitα 0)):
   (v.diva f κ unitα l a α b).Trust:=by
   exact ⟨hp,hh,v.ageEnd _ (by unfold Brole at *; omega),v.ageEnd _ ha,
          Nat.le_trans (Nat.le_add_right ..) (v.parentL ha he hl),h0.k,h0.grade,h0.grown,h0.heat,h0.holdp,
                              fun x hx y hy=>hg.orbit hy hx⟩
lemma bridge {unitα a l α t:ℕ}(b:Bool)(f:Producer)(h:u.D.active (v.c unitα 0))
      (he:t  ≤  u.D.high (v.c unitα 0)) :
    (v.diva f κ unitα l a α b).Bridge t := by
   let p:=v.diva f κ unitα l a α b

   refine ⟨he,?_,le_rfl,rfl,?_,?_⟩
   · exact v.awayT ..
   · cases b
     · change date (post (v.c unitα 0) PURE 0 t) + 1 ≤ t + κ
       rw [bellT]; have hz:=h0.k; omega
     change 0 ≤ _; omega
   change 2^(charge _ (Age.W (v.c unitα 0)) t)  ≤ 2^charge u.v.A (planets u.r u.x) (T u.r u.v u.x)
   apply Nat.pow_le_pow_right (by omega)
   have hs:=licensedW u.r ((Line.Chart.auth (u := u) (v.c unitα 0)).1 h)
   have hL := Night.cap_time u.r u.v u.x u.prog (v.c unitα 0) t he
   change charge u.v.A (Age.W (v.c unitα 0)) t  ≤ _
   unfold charge; gcongr
end Mantle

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

namespace ExactDerandomization.SiteX.Label
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Plaza _root_.OAI.ExactDerandomization.Sub
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At MintV Line Line.Fabric
noncomputable section
open scoped Classical
/- cap invocation program uses a common graph virtual q. -/
lemma reprise {u q l c b p k i s}(hp:Lot.Mane l c b k u p i s)(he:substitute l.x q=u):
                   Lot.Mane l c b k q (renbody p) i s:= Cog.renameR _ hp he

variable {q w h:ℕ}
lemma came (t:Ticket)(j:ℕ):
   (dec (Scheme.which (bell j (enc t) 0)):Ticket)=t:=by rw [bellV,dec_round]
lemma pickout(r:Rock q w h) (v:Tags)(p:Pose){n i j:ℕ}(u:List (ℕ×ℕ))
   (he:(i,j)∈ u)(b:Bool){l c B s a k}
   (hp:Lot.Mane l c B k (bell n (idx b i j) 0)
      (renbody (Ember.cutWay (coneX r p) (roadX r v true 10 9 0) (schedule r v) v.A
                                            (clim r.w.p) i j b)) s a):
   Lot.Mane l c B k (bell n (idx b i j) 0) (fold0 (r:=r) v p u) s a:=by
   induction u with
   | nil=> simp at he
   | cons x u ih=>
      obtain ⟨a1,b1⟩:=x
      by_cases hz: i=a1∧j=b1
      · obtain ⟨rfl,rfl⟩:=hz
        apply Lot.Mane.yes
        · unfold match0; simp only [idx,came,decide_true]
        cases b
        · exact Lot.Mane.no (by unfold outwardP; simp only [idx,came]) hp
        exact Lot.Mane.yes (by unfold outwardP; simp only [idx,came]) hp
      apply Lot.Mane.no _ (ih (by simpa [hz] using he))
      unfold match0; simp [idx,hz]
end
end ExactDerandomization.SiteX.Label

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

namespace Bloom12
variable {l:ℕ→List Swirl.Gem}(h0:Bloom12 v p κ l)
include h0

lemma funded (hS:u.v.A*(2*u.v.A+40)  ≤  u.v.slope)
    (_:v.Mantle κ)
    (hf:∀ i z b,i<v.Rslots→ 1 ≤ z→z  ≤ clim u.w0.p→∀ a y,
        Lot.Mane u.D.l u.v.slope ⟨u.D.W v.core12,0⟩ 1 (bell v.core12 (idx b i z) 0) (fullB u.r u.v u.s.pave) a y →
        Lot.Mane u.D.l u.v.slope ⟨u.D.W v.core12,0⟩ 1 (bell v.core12 (idx b i z) 0) u.D.l.P a y)
    (i:ℕ): u.D.Streams (v.slotWord i) ((v.alongE p κ).valueOf l (clim u.w0.p) i) := by
   let e:=v.alongE p κ; have hh:u.D.Suite v.core12:=h0.quilt.h.supply
   let k:=clim u.w0.p
   refine ⟨fun z hz x hx b r hr=>?_,fun z hz x hx b r hg=>?_,fun x hx z hz y hy r m he hp=>?_⟩
   · have he:u.D.pulseQ (v.slotWord i) z b=bell v.core12 (idx b i z) 0:=v.adding ..
     have hp:= (cap_dual hh).1 hz
     have hC := h0.mouth.clearsWay k i hp.1 z b hx hr
     let c:= e.valueOf l k i z b x
     have hi:Lot.Mane u.D.l (Ember.stepC e.A) ⟨u.D.W v.core12,0⟩ 1 (bell v.core12 (idx b i z) 0)
                 (renbody (Ember.cutWay e.p e.R e.D.s e.A k i z b)) (0,glove r x) (Dome.AtM c r x):=
             reprise hC (by simp [substitute]; rfl)
     have hj:i<v.Rslots:=hp.1; have hz1:z ≤  clim u.w0.p:= hp.2.2
     have hk: Lot.Mane u.D.l (Ember.stepC e.A) ⟨u.D.W v.core12,0⟩ 1 (bell v.core12 (idx b i z) 0)
                           (fullB u.r u.v u.s.pave) (0,glove r x) (Dome.AtM c r x):= by
        refine pickout u.r u.v u.s.pave _ ?_ b hi
        simpa only [Finset.mem_toList,neighbors,mem_product,mem_range] using (show i < v.Rslots ∧ z < clim u.w0.p+1 from ⟨hp.1,by omega⟩)
     have hn : 1 ≤  Ember.stepC e.A:=by
          have hs:=h0.quilt.h.skeleton; have hz:=h0.quilt.h.budget
          change _  ≤  e.A at hz; unfold Ember.stepC; change _ ≤ e.k at hs; nlinarith
     have hG := hf i z b hp.1 hp.2.1 hp.2.2 _ _ (hk.mono hS hn)
     have ht:= Night.pairbill u.r u.v u.x u.prog (v.slotWord i) z hz b
     have hg:u.D.pulseQ (v.slotWord i) z b  ≤  u.D.F.limit:=ht
     rw [he] at hg ⊢
     have hp0:u.D.D v.core12=1:=v.ageEnd _ (by decide)
     rw [← hp0] at hG
     exact hh.hired _ 0 hg (by have :=hh.shape.price; change 1 ≤ u.v.slope; change 2 ≤ u.v.slope at this; omega)
                   (by change u.v.slope ≤ u.v.slope; exact le_rfl) hG
   · have he:=h0.mouth.disp.1 hg
     exact ⟨(h0.mouth.pointIn he).1,h0.mouth.disp.2 ((Ember.Mouth.exchange0 b).1 he)⟩
   exact (h0.mouth.unique0 he hp).symm

lemma swell {pay o M}(hs:Certified p u (v.terminal false) M v.S0 v.S1 o pay){y}(he:y∈u.D.P):
    (l y).length=(flood v p y).card:=by
   let b:=v.alongE p κ; let F:=b.pie l clearG
   have ht : Deck.Licence F (h0.quilt.p.lit h0.quilt.h clearG u.D.cleared):=h0.mouth.fitL _ u.D.cleared
   let f(g:Swirl.Gem):= g.1.2
   have hg:(l y).toFinset.image f=flood v p y:=by
      ext a; constructor
      · intro hi; obtain ⟨j,hj,rfl⟩:=mem_image.1 hi
        obtain ⟨x,hx,i,hl,rfl,hk⟩:= (ht.trace0 he).1 (show j∈F.trace y from List.mem_toFinset.mp hj)
        change (p.coversF x i).map _=some y at hk; unfold coversF at hk
        split at hk
        · next he=> simp only [Option.map_some,Option.some.injEq] at hk; exact mem_filter.2 ⟨hx,i,he,hk⟩
        contradiction
      intro hi; obtain ⟨ha,i,hp,hq⟩:=mem_filter.1 hi
      have hw:i<v.Rslots:=hs.suit.lacks ha hp
      refine mem_image.2 ⟨pledge a i,List.mem_toFinset.2 ?_,rfl⟩
      change pledge a i∈F.trace y
      exact (ht.trace0 he).2 ⟨a,ha,i,hw,rfl,show (p.coversF a i).map _ = some y by
                                                        unfold coversF; rw [ite_eq_left hp]; simp [hq]⟩
   have hi : Set.InjOn f (l y).toFinset:= by
      intro c hc g hh hx
      obtain ⟨x,hA,i,hi,hc0,h1⟩:= (ht.trace0 he).1 (show c∈F.trace y from List.mem_toFinset.mp hc)
      obtain ⟨x',hB,j,hj,hh0,h2⟩:= (ht.trace0 he).1 (show g∈F.trace y from List.mem_toFinset.mp hh)
      have hf : x=x':=by rw [hc0,hh0] at hx; exact hx
      have hs1 {x i}(h:F.f x i=some y):p.awake x i ∧ p.locate x i=y:=by
          change (p.coversF x i).map _=some y at h
          unfold coversF at h; split at h
          · next hh=>simp only [Option.map_some,Option.some.injEq] at h; exact ⟨hh,h⟩
          contradiction
      subst x'
      obtain ⟨ha,hx1⟩:=hs1 h1; obtain ⟨hb,hx2⟩:=hs1 h2
      rw [hc0,hh0,hs.light.fair x i j ha hb (hx1.trans hx2.symm)]
   rw [← hg, card_image_iff.2 hi,List.toFinset_card_of_nodup (show (l y).Nodup from (ht.wheels _ he).unique)]
end Bloom12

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
variable (v:Fabric u)(f:Producer)
/- B rank roles station. -/
namespace Stand
variable (s:Stand)

namespace Law
variable {s k v f p M}(hp:s.Law v f p k M)
include hp

lemma promoted :∃ w,Ember.Forest.Archive (s.bank v f M k p w) := by
   obtain ⟨hi,hl,hI,hL,hB⟩:=hp.ready
   have hL0:¬Brole s.l:=by unfold Brole; omega
   have hI0:¬Brole s.i:=by unfold Brole; omega
   have hA0:¬Brole s.a:=by unfold Brole; omega
   let B:=s.cage v
   have hc:=hp.M0.suit.coil
   have heD:u.D.D (v.c s.l 0)=1:=v.ageEnd _ hL0
   have heA:u.D.D (v.c s.a 0)=1:=v.ageEnd _ hA0
   have heW:u.D.W (v.c s.l 0)+1 ≤ u.D.W (v.c s.a 0):=v.parentL hL0 hl hB
   have hq:u.D.high (v.c s.a 0) ≤ u.D.high (v.c s.l 0):=by
        unfold high; have he:=Nat.mul_le_mul_left u.D.slope (show u.D.W (v.c s.l 0)  ≤  _ from
                                           (Nat.le_add_right ..).trans heW); omega
   let e:=s.beacon v f p
   have ht:e.Trust:= hp.reg.ties hI0 hi hB _ hp.M0.suit hp.auth hp.heard
   have hx(a i:ℕ):∃ w,a∈ u.D.P→ i<v.Rslots→u.D.StageW (v.c s.l 0) a (hole s.o i) (u.D.high (v.c s.l 0)) k (f.scoreF M a i) w:=by
        by_cases hX:a∈ u.D.P∧ i<v.Rslots
        · obtain ⟨w,hW⟩:= (hp.M0.suit.voices a hX.1).ready i (hc.awake (hc.size0 _ hX.2))
          have ht : k*u.D.D (s.cage v).dataN=k:=by change k*u.D.D (v.c s.l 0)=k; rw [heD,mul_one]
          rw [ht] at hW; exact ⟨w,fun _ _=>hW⟩
        exact ⟨fun _=>0,fun he ht=> (hX ⟨he,ht⟩).elim⟩
   choose tape hw using hx
   let g:= s.bank v f M k p tape; have he(t:ℕ)(h:t  ≤  g.H) :g.topk.f e.D.x (e.Q t)=2^t :=by
      change Label.put u.r u.v u.x (e.Q t)=_
      unfold Label.put; rw [bellT]
      exact min_eq_right (Nat.pow_le_pow_right Nat.zero_lt_two
              (cap_time u.r u.v u.x u.prog _ t h))
   refine ⟨tape,ht,fun t hs=>hp.reg.bridge _ f hp.auth.stage hs,?_,he,fun t h0=>?_ ,rfl, hp.reg.space0, ?_⟩
   · intro i hi' a ha
     have hW:= hw a i ha hi'
     refine ⟨div_nonneg (hp.pos a i) (by positivity),?_,fun j hj=>?_⟩
     · exact hW.scored.1
     exact hW.scored.2 j (hj.trans hq)
   · change date (e.Q t)+1=_
     rw [bellT]
   dsimp only
   intro t h0 i hi0 j hj
   let y:=g.q t i j
   have hY:y=post (v.c s.l 0) s.o i (t-j):=by
       change followP s.l s.o u.x (e.Q t,i,j)=_
       unfold followP; rw [bellT]; have he:gob s.l u.x (e.Q t)=v.c s.l 0:=v.awayT _ _ _ _ _
       rw [he]
   change e.D.audible y∧date y  ≤  _ ∧ e.D.W (unitK y)<_ ∧ ∀ x∈e.D.P,e.D.echo y x= enc _
   rw [hY,bellU,bellT]
   refine ⟨u.spokenC hc.pos (Age.cpos _) _ _ _ (hc.awake (hc.size0 i hi0)) (Or.inr (by rw [show (uphold (s.cage v).dataN).1=s.l from by simp [uphold, c,rowL,clr,kit]]; exact hp.mode)),
                  le_rfl,heW,fun x hz=>?_⟩
   exact u.D.identity ((hw x i hz hi0).glad (t-j) (le_trans (Nat.sub_le _ _) (h0.trans hq)))

lemma identityN {x:ℕ}(w:ℕ→ℕ→Tape):
    (s.bank v f M k p w).scoreRank x= rank v.S0 (fun i=> M i x) s.k/(2:ℝ)^k:=by
   let e:=s.beacon v f p
   let g:=s.bank v f M k p w
   let S:= Ember.Forest.S e x
   let C:ℝ:=2^k; have hC:0<C:=by unfold C; positivity
   let F:= fun i=> M i x/C
   have hz : rank v.S0 F s.k =rank v.S0 (fun i=>M i x) s.k/C:=by
      have hh:F=fun i=>C⁻¹*M i x:=funext (fun i=>by unfold F; ring)
      rw [hh,scaled_rank (by positivity)]; ring
   let l:= hp.M0.light
   let j(i:ℕ):ℕ:=(token i).1
   have ha(i):i∈S → let a:=(token i).1; let b:=(token i).2
                       a∈v.S0 ∧ f.awake a b ∧ f.locate a b=x ∧ g.V0 i=F a ∧ enc ((a,b):Rill.History)=i:=by
       intro ht; obtain ⟨⟨a,b⟩,he,rfl⟩:=mem_image.1 ht
       have hs:= (mem_filter.1 he).2
       change (coversF f a b).map _=some x at hs
       simp only [token,dec_round]
       unfold coversF at hs; split at hs
       · next hc=>
         have hi : f.locate a b=x:=Option.some.inj hs
         refine ⟨(l.insured a b hc).1,hc,hi,?_,True.intro⟩
         change _=M a x/C; unfold Ember.Forest.V0; simp only [g,dec_round]
         unfold scoreF; rw [ite_eq_left hc,hi]
       contradiction
   have h0(v0:ℝ)(hv:0 ≤ v0) : (S.filter fun i=>v0 < g.V0 i).card =
                               (v.S0.filter fun i=>v0 < F i).card:=by
      let U:=S.filter fun i=>v0< g.V0 i
      have he: U.image j=v.S0.filter fun i=>v0<F i:=by
          ext i; constructor
          · intro hl; obtain ⟨a,h1,rfl⟩:=mem_image.1 hl
            obtain ⟨h1,h2⟩:=mem_filter.1 h1
            have he:=ha a h1; dsimp only at he
            exact mem_filter.2 ⟨he.1,h2.trans_eq he.2.2.2.1⟩
          intro hv'; obtain ⟨hv',hh⟩:=mem_filter.1 hv'
          have hC0:M i x≠0:=by intro hu; unfold F at hh; rw [hu,zero_div] at hh; linarith
          obtain ⟨a,hp0,hb0⟩:= l.defend i x hC0
          let c:=hole i a
          have hg:i∈u.D.P:=hp.plot.n0 hp.reg.chart hv'
          have h0:c∈S:=mem_image.2 ⟨(i,a),mem_filter.2
                  ⟨mem_product.2 ⟨hg,mem_range.2 (hp.M0.suit.lacks hg hp0)⟩,show (f.coversF i a).map _=some x from by
                                                unfold coversF; rw [ite_eq_left hp0]; exact congrArg some hb0⟩,rfl⟩
          have hq0 := ha c h0
          have hp1 : token c=(i,a):= by unfold c hole token; simp
          rw [hp1] at hq0; dsimp only at hq0
          exact mem_image.2 ⟨c,mem_filter.2 ⟨h0,hh.trans_eq hq0.2.2.2.1.symm⟩,by simp [j,hp1]⟩
      rw [← he]; symm
      apply card_image_iff.mpr
      intro i hi j1 hj hl
      have hu1:=ha i (mem_filter.1 hi).1
      have hu2:=ha j1 (mem_filter.1 hj).1
      unfold j at hl
      generalize heI : token i=x at *
      generalize heJ : token j1=y at *
      obtain ⟨i,i'⟩:=x; obtain ⟨j,j'⟩:=y; dsimp only at *
      subst j
      have hj:= l.fair _ _ _ hu1.2.1 hu2.2.1 (hu1.2.2.1.trans hu2.2.2.1.symm)
      subst j'; exact hu1.2.2.2.2.symm.trans hu2.2.2.2.2
   have ht(v0)(he:0 ≤ v0) : (v0<g.scoreRank x) ↔ v0< rank v.S0 F s.k:=by
      rw [Ember.Forest.scoreRank,rank_gt he,rank_gt he,h0 v0 he]
   rw [← hz]
   apply le_antisymm
   · by_contra! hx
     exact lt_irrefl _ ((ht _ (rank_nn ..)).1 hx)
   by_contra! hx
   exact lt_irrefl _ ((ht _ (rank_nn ..)).2 hx)
end Law
end Stand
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
namespace Bloom12
variable {l:ℕ→List Swirl.Gem}(ht:Bloom12 v p κ l)
include ht
theorem charm {o M pay}(hz:Certified p u (v.terminal false) M v.S0 v.S1 o pay)(ha:v.Mantle κ)(h:v.Good)
    (hh:∀ i,u.D.Streams (v.slotWord i) ((v.alongE p κ).valueOf l (clim u.w0.p) i)):
    ∃ tb:ℕ→ℕ→ℕ,v.Profession p tb:=by
   let C:= v.alongE p κ
   let T:=C.pie l clearG
   have hp : u.D.Suite v.core12:= ht.quilt.h.supply
   let K:=clim u.w0.p
   have hl:= ht.mouth.fitL clearG u.D.cleared
   have he(i)(x):∃ z,(z≠0→ p.awake x i ∧ z  ≤ K)∧
         (p.awake x i→(z≠0↔ (flood v p (p.locate x i)).card  ≤  K)) ∧
         (∀ j,0<j → j ≤ K → C.valueOf l K i j true x= if z=j then some (p.locate x i) else none):=by
      let y:=p.locate x i
      let F(j c:ℕ) := T.takes K i j x c
      have hc (j c): C.valueOf l K i j true x=some c ↔ F j c:= ht.mouth.disp
      have hh(j c)(he:F j c): p.awake x i∧ y=c:=by
          have he:= hl.entry he
          change (p.coversF x i).map Prod.snd=some c at he
          unfold coversF at he; split at he
          · next hw=> exact ⟨hw,Option.some.inj he⟩
          contradiction
      by_cases hg:p.awake x i ∧ (flood v p y).card  ≤  K
      · obtain ⟨h0,h1⟩:=hg
        have he:=(hz.light.insured x i h0)
        have hm:y∈u.D.P:=Good.n1 ha.chart h he.2
        have hf:x∈u.D.P:=Good.n0 ha.chart h he.1
        rw [← ht.swell hz hm] at h1
        have hr:i<v.Rslots:=hz.suit.lacks hf h0
        have hL: pledge x i∈ l y:= by
          change _ ∈ T.trace y
          exact (hl.traceL hm).2 ⟨hf,hr,show (p.coversF x i).map _=some y by
                                                  rw [Producer.coversF,ite_eq_left h0]; rfl⟩
        obtain ⟨a,b,hg⟩:= List.mem_iff_append.mp hL
        let j:=a.length+1
        have hP:F j y:=⟨hm,h1,a,b,hg,rfl⟩
        have hx:j ≤ K:=(Deck.rimmem hP.2.2).2.2.trans h1
        have ht1: j≠0:=by unfold j; omega
        refine ⟨j,fun _=>⟨h0,hx⟩,fun _=>iff_of_true ht1 ?_,
                        fun i0 ho hk=>?_⟩
        · rw [← ht.swell hz hm]; exact h1
        split
        · next hx=> subst i0; exact (hc j y).2 hP
        next he0=>
          cases hf:C.valueOf l K i i0 true x with
          | none=>rfl
          | some u=> have hv:=hl.agree hP ((hc i0 u).1 hf)
                     exact False.elim (he0 hv.2)
      refine ⟨0,by simp,fun hw=>iff_of_false (by simp) (fun hf=>hg ⟨hw,hf⟩),fun j hr hi=>?_⟩
      rw [ite_eq_right (by omega)]
      cases hk:C.valueOf l K i j true x with
      | none=> rfl
      | some t=>
        have hu := (hc j t).1 hk
        obtain ⟨ha,rfl'⟩:=hh j t hu
        refine False.elim (hg ⟨ha,?_⟩)
        rw [rfl',← ht.swell hz hu.1]
        exact hu.2.1
   choose tb hb using he
   refine ⟨fun x i=>tb i x, hp.stage,fun x i=> (hb i x).1,fun x i=>(hb i x).2.1,
                  fun x hx i hA t hB hS=>?_⟩
   have hs:=hh i
   have hz' :u.D.dual (v.slotWord i) t:=(cap_dual hp).2 ⟨hA,hB,hS⟩
   exact ⟨hz',hs.canonicalS, (hs.lines hz' hx _).trans ((hb i x).2.2 t hB hS)⟩
end Bloom12

variable (v0:Tags)

lemma vocal (o g i t:ℕ)(f:Site):startsP u.r u.x (bell (v.c o g) i t,f)=true ↔ v.activeR:=by
    unfold startsP; rw [bellU]
    simp only [uphold,c,rowL,clr, Wire.eq,decide_eq_true_eq]
    exact v.workR.symm
lemma rankName (i t o g:ℕ):who (bell (v.c o g) i t)=o:=by
    unfold who; rw [bellU,ite_eq_right (show v.c o g ≠ 0 from Age.cpos _)]
    simp [c,uphold,rowL,clr,kit]

theorem tribunal {o M pay}(hz:Certified p u (v.terminal false) M v.S0 v.S1 o pay)(ha:v.Mantle κ)
    (h:v.Good) (hp:u.D.Suite v.core12) (hr:u.D.Heard v.core12) (hx:v.activeR)
    (hA:u.v.A*(2*u.v.A+40)  ≤  u.v.slope)
    (he:u.s.scripted 12 =capprog u.r u.v u.s.pave):∃ tb,v.Profession p tb:=by
   let C:=v.alongE p κ
   have h1:C.Trust:=ha.ties (by decide:¬Brole 10) (by omega) (by omega) true hz.suit hp hr
   have hQ:C.Quilt:=
            ⟨h1, ha.bridge true p hp.stage (Nat.zero_le _), rfl, rfl⟩
   obtain ⟨l,hL⟩:= hQ.quilted
   have hT : Bloom12 v p κ l := ⟨hQ,⟨hL⟩⟩
   refine hT.charm hz ha h (hT.funded hA ha ?_)
   intro i z b hX hz hZ a y hY
   refine (Line.Chart.assigned (u := u)) hp.stage (bellU ..) ?_
   rw [v.rankName (o:=12)]
   change Lot.Mane _ _ _ _ _ (u.s.scripted 12) _ _
   rw [he]; exact .yes ((v.vocal ..).2 hx) hY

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

section

namespace ExactDerandomization.SiteX.Line.Fabric
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Plaza _root_.OAI.ExactDerandomization.Sub
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At MintV Line Line.Fabric Producer Label Ember.Forest
noncomputable section
open scoped Classical

variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
namespace Stand
variable (s:Stand)
namespace Law
variable {s k v f p M}(hp:s.Law (u:=u) v f p k M)
include hp

set_option maxHeartbeats 1000000 in
theorem ardent (hc:s.tollD u  ≤  u.v.slope)(hq:s.a=13∨s.a=16)
    (hl:u.s.scripted s.a=s.score0 u.r u.v u.s.pave){x}(hx:x∈u.D.P):
    u.D.Voice (v.c s.a 0) x (hole 1 0) (s.H v) k (rank v.S0 (fun i=> M i x) s.k):=by
    obtain ⟨f0,hA⟩:=hp.promoted
    let q:=s.bank v f M k p f0
    have ht := hA.fullplan hx; let e:=s.beacon v f p; let j:=v.c s.a 0
    let F:= q.scoreTape x
    have hs: Checked F (q.scoreRank x) q.H:=hA.estimated x
    refine ⟨F,⟨?_,?_⟩⟩
    ·  rw [← hp.identityN f0]; exact hs
    intro t he b hb
    let y:=(e.D.orch e.u x e.slotv)
    have hp0 :Dome.glove b x  ≤  u.D.F.limit:=hp.auth.shape.account _ hx b hb
    have hn:(s.cage v).visN=v.c s.i 0:=rfl
    obtain ⟨hg,hB⟩:= ht (Dome.glove b x) ⟨_,hb,rfl⟩
    let c:=enc (dsign F t)
    have hC := hB.digits t he
    let r:=post j 1 0 t
    have hlQ: u.smallQ j 0:=by
       have hh:1 ≤ u.eye.e:= le_trans (by omega) hp.M0.suit.coil.baseC
       unfold Line.smallQ ConeX.wideQ; rw [lb_zero]
       have he1:= hp.auth.well.1
       change 1 ≤  u.eye.e*u.D.D j; change 0< u.D.D j at he1; nlinarith
    have hw : Lot.Mane u.D.l (s.tollD u) ⟨u.D.W j,t⟩ (u.D.D j) r (u.s.scripted s.a)
                               (0,glove b x) (c,glove b x):=by
       rw [hl]; unfold score0
       change Lot.Mane u.D.l (s.tollD u) ⟨u.D.W j,t⟩ (u.D.D j) (post j 1 0 t) (renbody q.engine) (0,glove b x) (c,glove b x)
       have he0: Label.substitute u.x (post j 1 0 t) = post j Label.PURE 0 t:=by simp only [substitute,bellT,bellU,post]
       apply reprise (u:=post j Label.PURE 0 t) ?_ (show Label.substitute u.D.l.x _=_ from he0)
       exact hC
    have hR: who r=s.a:= rankName (v:=v) _ _ s.a 0
    have hy: Lot.Mane u.D.l (s.tollD u) ⟨u.D.W j,t⟩ (u.D.D j) r u.D.l.P
                               (0,glove b x) (c,glove b x):=by
       apply (Line.Chart.assigned (u := u)) hp.auth.stage (bellU ..)
       rw [hR]
       unfold codeRank
       rw [ite_eq_right (by omega),ite_eq_right (by omega)]
       exact hw
    exact hp.auth.hired _ t (u.Launch hp.auth.stage 0 1 t hlQ (by omega) he)
                                        (by unfold tollD powder; omega) hc hy
end Law

end Stand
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

lemma greenUp {r:Rock q w h} (e:r.w.Proof):∃ p:MintV,Green r p:=by
    have he (c:ℝ):∃ p:ℕ,c ≤ massB p 1 := by
      obtain ⟨p,h⟩:= exists_nat_gt c
      exact ⟨p,h.le.trans (swellB (by omega)).le⟩
    obtain ⟨k,hk⟩:=he (e.T.size^4)
    obtain ⟨c,hc⟩:=he e.T.R
    obtain ⟨w,hw⟩:=he (1000/delta)
    let v:=4+Pass.reserve r.w
    let p:MintV:=⟨k,v,c+16+v+20+2*k,w⟩
    refine ⟨p,⟨e,hk,le_trans hc (mass_mono (by dsimp only [p]; omega) _)⟩,?_,le_rfl,?_⟩
    · apply le_trans (inv_anti₀ (div_pos (by norm_num) dp) hw)
      exact le_of_eq (by simp)
    change 16+(v+(20+2*k)) ≤ _
    dsimp only [p]; omega

namespace Green
variable {p:MintV} (h0:Green r p)
include h0
lemma tested : p.fine:=by
   unfold MintV.fine; have hh:=h0.honest; omega
end Green

end Bank
open Bank
namespace Stone
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
variable (v:Fabric u)

namespace Rector
variable {v:Fabric u}{p:MintV}(h0:Rector v p)
include h0
lemma endUnits (a:ℕ) (hj:a=14∨a=15∨(a=12 ∧ delta0 (bitR v.t))∨(a=16∧redV (bitR v.t))):
        u.D.Suite (v.c a 0):=by
   apply Fabric.Good.booked h0.chart h0.good
   · rw [Age.Period,ite_eq_right (by unfold Brole; omega)]; omega
   exact ⟨rightR _,Or.inr (by grind)⟩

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
lemma between0 : Chor k c T s (sQ f) (smooth x):=by
    exact h.lo0 (by simpa only [Nat.cast_one]  using h.rove c 1) (h.up0 h.sil he)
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
lemma everF {i:ℕ}{x y:Cub CoinQuery Coin}:same (.solo i x) (.solo i y):=⟨rfl,rfl,fun _=>rfl⟩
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
lemma goal0(x:ℕ)(h:p.works):p.fwd0 x=smooth (p.raw0 x p.tire.L):=by
    have he:p.fwd0 x=(Peek.activeV u.plotM p.p p.r p.m p.dye) x:=by
        exact congrArg (fun u:Paint _=> u p.dye x) (ite_eq_left h)
    rw [he]
    by_cases he:x∈p.S
    · change (if x∈p.S then _ else _)=_; rw [ite_eq_left he]; unfold raw0; rw [ite_eq_left he]
    change (if x∈p.S then _ else _)=_
    rw [ite_eq_right he]; unfold raw0; rw [ite_eq_right he]; simp [smooth]

lemma pos0(x:ℕ):p.raw0 x 0=0:=by unfold raw0;rw [Flame.prefix0];split<;>rfl
lemma next0(x i) : p.raw0 x (i+1)=p.raw0 x i+p.chipV x i:=by
   unfold raw0 chipV; rw [← Flame.next]; split;rfl;norm_num

lemma pays(k:MintV)(x i):
   |p.actual k x (i+1)| ≤ k.roofX (gap p.m i):=by rw [actual,k.shore]; apply Buf.sat_size; exact (mass0 ..).le
lemma clamp0(k:MintV)(x i)(h:k.fine)(hj:i ≤ Age.L p.m)(ho:p.VoteM k x i):
     p.actual k x i=sat (k.shellQ p.m i) (p.raw0 x i):=by
   induction i with
   | zero=> rw [p.pos0]; exact (Buf.sat_id (by simp only [abs_zero];unfold MintV.shellQ;positivity)).symm
   | succ i ih=>
     rw [actual,p.next0]
     let s:=k.shellQ p.m i
     have hz:0≤ s:=by unfold s MintV.shellQ; positivity
     have hf:p.actual k x i=sat s (p.raw0 x i):= ih (by omega) (fun j hh=> ho j (by omega))
     have hx: |p.actual k x i| ≤ s:=by rw [hf]; exact Buf.sat_size hz _
     apply Buf.sat_add ?_ ((Buf.sat_id hx).trans hf)
                            (by rw [k.shore]; exact (mass0 ..).le)
     have hr :=ho i (by omega)
     let y:=p.chipV x i
     have hy : Buf.ht (Buf.line y)=|y|:=by simp [Buf.ht]
     exact hy ▸ k.decor h (by omega) _ (hy.symm ▸ hr)
lemma settle {x k}(h:p.VoteM k x (Age.L p.m))(hc:p.works)(ht:k.fine):
     p.fwd0 x=smooth (p.actual k x (Age.L p.m)):= by
   let H:=k.shellQ p.m (Age.L p.m)
   have he := p.clamp0 k x (Age.L p.m) ht le_rfl h
   have hr :1 ≤ H:=by unfold H MintV.shellQ; exact mass1 ..
   rw [p.goal0 x hc,he]; change smooth _ = smooth (sat H (p.raw0 x p.tire.L))
   unfold sat clip smooth; grind

namespace Counsel
variable {v:OrbitV u}{k:MintV} (h0:Counsel v k)
include h0
lemma unitV : u.D.Suite (v.channel 17 0):=by
   apply h0.hp.rent
   exact ((Line.Chart.courseV (u := u)) v.dye).2 ⟨h0.he.1,(show 0<(1:ℕ) from Nat.one_pos),⟨rightV _,Or.inr rfl⟩,h0.he.2⟩
lemma pred0 {i:ℕ}(he:i < Age.L v.m)(hp:v.works):
     u.D.Suite (v.channel 5 i):=by
   have hw:operateV u.w0 v.m (bitV v.p):=by
       unfold operateV; rw [recovered]; exact of_decide_eq_true hp
   apply h0.hp.rent
   exact ((Line.Chart.courseV (u := u)) _).2 ⟨h0.he.1,he,⟨rightV _,Or.inl ⟨rfl,hw⟩⟩,h0.he.2⟩
omit h0 in
lemma heightZ (a i):u.D.D (v.channel a i)=slackT v.m a i:=u.rolff ..
omit h0 in
lemma costZ (a i):u.D.W (v.channel a i)= Age.weight v.m a i:=u.rolfe ..
omit h0 in
lemma foreign (s:Fabric u){i:ℕ}(h:s.m+gap v.m i ≤ v.m) (a g):
      u.D.W (s.c a g)+u.D.D (v.channel 5 i) ≤ u.D.W (v.channel 5 i):=by
    rw [Vessel.OrbitV.Counsel.heightZ,Vessel.OrbitV.Counsel.costZ,Stone.W]
    exact Age.renewal h

end Counsel

end OrbitV
end
end ExactDerandomization.Vessel

end

section

namespace ExactDerandomization.Vessel
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring
noncomputable section
open scoped Classical

namespace Sun
variable (p:MintV)(f:Knob)

variable {q w h:ℕ}
namespace Script
open Cambria.Wear Cambria.Wear.Paper
lemma invar(p:MintV)(f g:Knob)(l n:Cog): same (script f p l) (script g p n):=by
   have hf:same (.heap true (appear f p) (sail p l)) (.heap true (appear g p) (sail p n)):=⟨rfl,rfl,fun _=>rfl⟩
   let a:= Lu.psum (.use (prior p) (velvet f p)) (.heap true (appear f p) (sail p l))
   let b:= Lu.psum (.use (prior p) (velvet g p)) (.heap true (appear g p) (sail p n))
   have ha:same a b:=same.plies (Paper.use ..) hf _
   have he: ∀ {x y:Lyric},same x y → same (Lu.clippy x a) (Lu.clippy y b) :=
        fun h=> same.plies h (same.plies (same.plies (Paper.oneself _) h _) ha _) _
   exact (he (x:=_) everF).stow _
lemma estimate(r:Rock q w h)(f:Knob)(p:MintV)(g:Cog)(c:ℕ):
    let s:=script f p g
    let P:= priceC r p c
    c ≤ P ∧ s.cost c ≤ P ∧s.tail ≤ P:=by
   intro s P
   have h:=invar p f (knob r Cambria.Wear.Paper.noneT) g Cargo.knock
   change same s _ at h; obtain ⟨-,hx,hp⟩:=h
   rw [hx,hp]; unfold P priceC;dsimp only; omega
end Script
end Sun
namespace Basket
open Sun

variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
namespace Sack
variable (s:Sack u)
namespace Ground
variable {s:Sack u}(he:s.Ground)
include he
omit he in
lemma wages:u.D.D s.a=s.d:=Vessel.OrbitV.Counsel.heightZ ..
lemma pro : u.D.Suite s.a:=he.hc.pred0 he.hk he.ha
lemma guest {x:ℕ}(hx:x∈u.D.P)(j): Standard (s.home x j) (campk (I u)) s.τ:=by
   have hs:s.τ  ≤  u.D.H:=by
       unfold τ; rw [←(Vessel.Basket.Sack.Ground.wages (s := s))]; exact Studio.stayedC he.pro le_rfl he.pay
   exact ⟨Studio.positioned he.pro hx _ _, spanFilm (Studio.vital _ hs) ..⟩
omit he in
lemma phase0 (x j:ℕ): Reed.V u.x (s.home x j).info=((s.a,j,0):Stool):=Wire.eq _
omit he in
lemma deco0: (dec (s.a):Crt)=s.v.c s.i :=by unfold a OrbitV.channel vecL clr;rw [Wire.eq]
end Ground
end Sack
end Basket
end
end ExactDerandomization.Vessel

end

section

namespace ExactDerandomization.Gamut
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Night Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats _root_.OAI.ExactDerandomization.Sub
open Rain Spring
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}

namespace Shift
variable (u:Line (q:=q) (w:=w) (h:=h))
lemma audible {i:ℕ}(he:u.D.audible i):
   unitK i≠0∧ i=post (unitK i) (opt i) (posn i) (date i) ∧
                  Orbit.taps (dec (unitK i):Crt).1 (opt i) (date i)∧ u.smallQ (unitK i) (posn i):=by
   obtain ⟨h1,h2,h3,h4,h5⟩:= of_decide_eq_true he
   exact ⟨h1,h3,h4,h5⟩

lemma motion {v t:ℕ}(he:u.D.dual v t):v=hole (cell v) (Scheme.inside v)∧
     (if cell v=0 then Scheme.inside v ≤ u.v.bonus ∧ t ≤ u.v.bonus else (uphold (cell v)).1=12):=by
   obtain ⟨ha,hb⟩:= of_decide_eq_true he
   constructor
   · exact ha
   split
   · next h=>
     change (if cell v=0 then Scheme.inside v ≤ u.v.bonus ∧ t ≤ u.v.bonus else _) at hb
     rwa [ite_eq_left h] at hb
   next h=>
   change (if cell v=0 then _ else licensed _ _ _ ∧ _ ) at hb
   rw [ite_eq_right h] at hb; exact hb.2.1

/-- Hear open units by two predicates. -/
lemma asked(a) (hm : ∀ i j o,a≠0→Orbit.taps (uphold a).1 o j→u.smallQ a i→j  ≤  u.D.high a→
                    ∀ x∈u.D.P,∃ z,u.D.swears (post a o i j) x z)
     (hc :∀ i t,u.D.dual (hole a i) t→ ∃ f,u.D.Streams (hole a i) f) :
   u.D.Ears0 a:=by
    constructor
    · intro q h hp hv x hx
      obtain ⟨ht,h1,h2,h3⟩:= Shift.audible _ hp; rw [h] at h1 h2 h3 ht
      obtain ⟨z,hz⟩:=hm _ _ _ ht h2 h3 hv _ hx
      exact ⟨z, h1.symm ▸ hz⟩
    intro p hf ⟨z,he⟩
    have ht:p=hole a (Scheme.inside p):=(motion u he).1.trans (congrArg (fun i=>hole i (Scheme.inside p)) hf)
    obtain ⟨b,hb⟩:=hc (Scheme.inside p) z (ht ▸ he)
    refine ⟨b,?_⟩; rwa [ht]
lemma incline {a:ℕ}(ha:a≠0)(hp:(uphold a).1≠12):∀ i t,u.D.dual (hole a i) t →
        ∃ f,u.D.Streams (hole a i) f:=by
    intro i t h
    have hz:=(motion u h).2
    rw [show cell (hole a i)=a from by simp [cell,hole],ite_eq_right ha] at hz
    contradiction
lemma free {a r:ℕ}(he:a≠0)(ht:(uphold a).1=r)(hk:∀ i t,¬ Orbit.taps r i t) (h:r≠12):u.D.Ears0 a:=
    asked _ a (fun _ t i _ hu=>False.elim (hk i t (ht ▸ hu))) (incline _ he (ht.symm ▸ h))

lemma basic(hp:u.Chart):u.D.Ears0 0 :=
    asked _ _ (fun _ _ _ h=>False.elim (h rfl)) (fun i _ _=>⟨_,hp.bootsBasic i⟩)

open Line.Fabric
lemma earsTag(p:Fabric u)(a i:ℕ)
    (he:a=1∨a=3)
    (hr:∀ x∈u.D.P,∀ j,u.smallQ (p.c a i) j →∃ b,u.D.swears (post (p.c a i) 0 j 0) x b):
     u.D.Ears0 (p.c a i):=by
   apply asked
   · intro j k o h0 ht hk hy x hx
     rw [Stone.roleR] at ht
     have hx':o=0∧k=0:=by unfold taps colorQ omegaQ at ht;omega
     rw [hx'.1,hx'.2]; exact hr x hx j hk
   apply incline _ (Age.cpos _); simp [uphold,Foil.kit] ; omega

lemma terminal(p:Fabric u)(k:MintV)(f)(hp:p.Tgood k f):
    u.D.Ears0 (p.c 9 0) :=by
     apply asked
     · intro i j t hl h hi hh x hx
       rw [Stone.roleR] at h
       have hv(b:Bool):= (hp.secure b).suit
       obtain h|h:=h
       · have hz:j=0:=h.2.2
         subst j
         unfold omegaQ at h
         rcases h.2.1 with h|⟨-,h⟩
         · subst t; exact ⟨_,((hv false).trace x hx).next i hi⟩
         subst t; exact ⟨_,((hv true).trace x hx).next i hi⟩
       have he:t=4:=by unfold colorQ at h;omega
       subst t
       obtain ⟨w,hE⟩:= ((hv true).voices x hx).ready i hi
       exact ⟨_, hE.glad j hh⟩
     apply incline _ (Age.cpos _); simp [uphold,Foil.kit]
lemma eventE(p:Fabric u)(k:MintV)(f)(hp:p.Efine k f):
    u.D.Ears0 (p.c 14 0):=by
     apply asked
     · intro i j t hl h hi hh x hx
       rw [Stone.roleR] at h
       have hv:=hp.sector.suit
       obtain h|h:=h
       · have hz:t=0∧j=0:=by unfold omegaQ at h;omega
         rw [hz.1,hz.2]; exact ⟨_,(hv.trace x hx).next i hi⟩
       have he:t=1:=by unfold colorQ at h;omega
       subst t
       obtain ⟨w,hE⟩:= (hv.voices x hx).ready i hi
       exact ⟨_,hE.glad j hh⟩
     apply incline _ (Age.cpos _);simp [uphold,Foil.kit]

lemma court(p:Fabric u) (hs:u.D.Suite p.core12)(hr:∀ i<p.Rslots,∃ f,u.D.Streams (p.slotWord i) f):
    u.D.Ears0 p.core12:=by
     apply asked
     · intro i j t he hu
       rw [show (uphold p.core12).1=12 from Stone.roleR ..] at hu
       unfold taps colorQ omegaQ at hu; omega
     intro i z he;exact hr i ((Line.Fabric.cap_dual hs).1 he).1

end Shift
end
end ExactDerandomization.Gamut

end

section

namespace ExactDerandomization.Gamut
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Night Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats _root_.OAI.ExactDerandomization.Sub
open Line.Fabric Producer
open Rain Spring
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
namespace Pond
variable (p:MintV)(v:Fabric u)

namespace Books
variable {p v k}(hB: Books (u:=u) p v k)
include hB
omit hB in
lemma nonn {c:ℝ} (p:Trio)(b:ℕ→Blob)(a:At.Grid)(h:TS a.z c p) (g:Bool)(x y:ℕ):0≤a.pre b p g x y:=by
    unfold At.Grid.pre; split;exact h.nn ..; rfl
lemma echoR {f}(hh:v.Tgood p f) (hp:u.D.Suite (v.c 13 0))(hs:u.D.Heard (v.c 13 0)):
   TracedR v:=by
   let s:=reapT u.w0
   have he : s.Law v (f true) k 0 (v.aimE true):=by
       refine ⟨hB.bod,hB.iris.good,hp,hs,?_,?_ ,hh.secure true,?_⟩
       · change 11<13∧ 9<13∧5<(11:ℕ)∧5< (9:ℕ)∧(13:ℕ) ≤64;omega
       · exact Or.inl ⟨rfl,rfl⟩
       intro x i; unfold Producer.scoreF; split
       · obtain ⟨v0,-⟩:= hB.iris.book.saving.money
         exact Gamut.Pond.Books.nonn _ _ _ (v0.T.support v.t.tag) _ _ _
       rfl
   intro x hx
   exact Stand.Law.ardent he hB.urn (Or.inl rfl) hB.readT hx

lemma echoE {f}(h:v.Efine p f) (hp:u.D.Suite (v.c 16 0))(hs:u.D.Heard (v.c 16 0)):TracedE p v:=by
   let s:=reapE u.w0
   have he : s.Law v f k p.coin v.finalE:=by
       refine ⟨hB.bod,hB.iris.good,hp,hs,?_,?_ ,h.sector,?_⟩
       · change 15<16∧ 14<16∧ 5<(15:ℕ)∧ 5<(14:ℕ)∧(16:ℕ) ≤64;omega
       · exact Or.inr ⟨rfl,rfl⟩
       intro x i; unfold Producer.scoreF; split
       · unfold Fabric.finalE forecast current; dsimp only; split
         · change 0≤ v.grid.pre v.grains (v.t.trio u.plotM) v.t.two x (f.locate x i) *
                                      v.grid.incG v.grains (f.locate x i)*
                     v.t.tower u.plotM v.roll v.m (crossP v.dye) (f.locate x i)
           obtain ⟨v0,-⟩:= hB.iris.book.saving.money
           refine mul_nonneg (mul_nonneg ?_ (v.grid.incG_bounds ..).1) ?_
           · exact Gamut.Pond.Books.nonn _ _ _ (Tonic.fee (s:=u.plotM) v0.T hB.iris.good.2) ..
           unfold Quest.tower;split
           · exact (gamma_mem ..).1
           exact zero_le_one
         exact le_refl _
       rfl
   intro x hx
   exact Stand.Law.ardent he hB.ern (Or.inr rfl) hB.readE hx

end Books
end Pond

end
end ExactDerandomization.Gamut

end

section

namespace ExactDerandomization.Vessel
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring
open Cambria Wear Blade Fort
noncomputable section
open scoped Classical
variable {q w h:ℕ}
namespace GoodF
open Paper

lemma bloss (r:Rock q w h)(x y:Tags) : same (actorP r x) (actorP r y):=by
    have h(i):same (bootsY (P r x) i) (bootsY (P r y) i):=by
         induction i with
         | zero=> exact oneself Lu.zeroE
         | succ i ih=> exact same.plies ih (Paper.use ..) _
    exact (h _).red
lemma estimated(p:MintV)(r:Rock q w h)(v:Tags):
   let c:= hour p r; let u:=treasury p r
   2  ≤ c ∧powder 100 ≤ c∧ c ≤ u∧∀ j l,
    (l=base r ∨ l=genus p∨l=fresh r p v ∨ l=mixC r p v j) →
          (reset l p.prism).tail ≤ u ∧ (reset l p.prism).cost c  ≤ u:=by
   intro c u
   let H(l:Lyric) := l.tail+(reset l p.prism).cost c+(reset l p.prism).tail
   have hu:u = c+ H (base r) + H (genus p)+H (fresh r p noneT)+H (mixC r p noneT 0):=rfl
   have he {l p2:Fret.Lyric} (h:same l p2) : H l=H p2:=by
       unfold H; rw [h.2.1]; have hh:=h.stow p.prism; rw [hh.2.2,hh.2.1]
   have hv:same (fresh r p noneT) (fresh r p v) :=
        ((oneself _).plies (bloss r _ _) _).plies (oneself _) _
   have hw(j):same (mixC r p noneT 0) (mixC r p v j) :=
        (((oneself _).plies (bloss r _ _) _).plies (oneself _) _).plies (Paper.use ..) _
   have h2:Cambria.Era.tariff r  ≤ c:=Nat.le_add_right ..
   have hp:=Era.billed r
   rw [hu]; refine ⟨by omega,by omega,by omega,fun j l h=>?_⟩
   have hh (k) : (reset k p.prism).tail ≤ H k ∧ (reset k p.prism).cost c ≤ H k:=by
         unfold H;omega
   obtain ⟨ht,hq⟩:=hh l
   rw [he hv,he (hw j)]; grind

end GoodF

end
end ExactDerandomization.Vessel

end

section

namespace ExactDerandomization.Vessel.Basket.Sack.Ground
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring Sun
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {s:Sack u}(hg:s.Ground)
include hg

omit hg in
lemma smoke (x:ℕ)(j:ℕ):trigger.f u.x (s.home x j).info=decide (s.i=0):=by
   change decide ((dec (Reed.V _ _).1:Crt).2.1.2=0)=_
   rw [Vessel.Basket.Sack.Ground.phase0,Vessel.Basket.Sack.Ground.deco0]
omit hg in
lemma choir0 {i:ℕ}(h:s.i=i+1)(x j:ℕ):
    crystal.f u.x (s.home x j).info=hole (s.v.channel 5 i) (hole 1 0):=by
   change hole (Blade.Crest.pastC (dec (Reed.V _ _).1) 5) _=_
   rw [Vessel.Basket.Sack.Ground.phase0,Vessel.Basket.Sack.Ground.deco0]
   have hm:Blade.Crest.pastC (s.v.c s.i) 5=s.v.channel 5 i:=by
      unfold Blade.Crest.pastC; refine congrArg enc (Prod.ext rfl (Prod.ext ?_ rfl))
      refine Prod.ext rfl ?_; change s.i-1=i;omega
   rw [hm]

lemma waitsage {x:ℕ} (hx:x∈u.D.P)(h:s.priorE x) :
   let t:=s.k; let f:=s.home x 0
   f.band s.c s.τ (prior t) (velvet (I u) t) (s.v.actual t x s.i):=by
   intro t f
   have hp0:= hg.pro; have hR:=hg.hc
   have hp:=hg.guest hx 0
   by_cases he:s.i=0
   · apply Song.pinTrue Sun.trigger ((Vessel.Basket.Sack.Ground.smoke (s := s) x 0).trans (decide_eq_true he))
     rw [show s.v.actual t x s.i=0 from ?_]
     · exact steam _ _ hp hg.pawl.1
     rw [he]
   obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero he
   let q:=s.v.channel 5 j
   have hb:u.D.D q=2*(u.D.D s.a):=by
      change u.D.D (s.v.channel 5 j)=2*u.D.D (s.v.channel 5 s.i)
      rw [Vessel.OrbitV.Counsel.heightZ,Vessel.OrbitV.Counsel.heightZ,hj]
      exact gap_step (by have :=hg.hk; omega)
   have hc:u.D.W q+u.D.D s.a ≤ u.D.W s.a:=by
      change u.D.W _+u.D.D (s.v.channel 5 s.i)≤ u.D.W (s.v.channel 5 s.i)
      unfold q; rw [Vessel.OrbitV.Counsel.heightZ,Vessel.OrbitV.Counsel.costZ,Vessel.OrbitV.Counsel.costZ,hj]
      exact Age.oldpay (by have :=hg.hk; omega) (by decide) (by decide)
   apply Song.pinFalse Sun.trigger ((Vessel.Basket.Sack.Ground.smoke (s := s) x 0).trans (decide_eq_false he))
   have ht : s.τ ≤ u.D.high q:=by
      unfold Sack.τ; rw [←(Vessel.Basket.Sack.Ground.wages (s := s))]
      exact Studio.soonerC hp0 hc hg.pay le_rfl
   apply Bullet.clef u.D hp0 hg.pawl.2.2 hx hc ((Vessel.Basket.Sack.Ground.choir0 (s := s)) hj x 0) ht
   have hS := (h j hj).untilX
   change u.D.Voice q x (hole 1 0) _ _ _ at hS
   have hv:s.v.actual t x s.i=s.v.actual t x (j+1):=by rw [hj]
   have hh:t.sealR * u.D.D q=prior t* u.D.D s.a:=by rw [hb]; unfold prior;ring
   rw [hv,←hh]; exact hS

lemma surfaces {x:ℕ}(hx:x∈u.D.P):
    let k:=appear (I u) s.k
    k.n.f u.x (s.home x 0).info=s.Pn:=by
   intro k; have he:= stable_home (hg.guest hx 0).st
   let d:=(s.home x 0).d
   change (((campk (I u)).bank.f u.x (s.home x 0).info)^s.k.vol)=_
   rw [show (campk (I u)).bank.f u.x (s.home x 0).info = 2^d from he.2.2,←pow_mul,show d=s.d from (Vessel.Basket.Sack.Ground.wages (s := s)), mul_comm];rfl
lemma housing {x:ℕ}(hx:x∈u.D.P){g:ℕ→ℝ}(hf:harvest s x g) :
   let i:=s.c
   let v:=s.home x 0
   let k:=appear (I u) s.k
   Chor (campk (I u)) i s.τ v (.heap true k (sail s.k s.g)) (s.v.chipV x s.i):=by
   intro i v k
   have hs:v.freq k=range s.Pn:=congrArg range (hg.surfaces hx)
   have hp:= hg.guest hx 0
   rw [←hf.matchesV,←hs]; refine Lyric.Chor.little hp.st ?_ ?_
   · rw [show k.n.f v.l.x v.info=s.Pn from hg.surfaces hx,show v.d=s.d from (Vessel.Basket.Sack.Ground.wages (s := s))]
     apply Nat.pow_lt_pow_right (by omega);change s.k.vol*s.d<(s.k.vol+1)*s.d
     have hc:=gap_pos s.v.m s.i; change 0 < s.d at hc; nlinarith
   intro i hi
   have ht : v.bench k i=s.home x i:=by simp [k,v,home,Studio.stk,bench,film, panelx,appear,Branch.port,stairs]
   rw [ht]; rw [hs] at hi; exact .byear (hf.limb i (mem_range.1 hi))

omit hg in
lemma total {x:ℕ}(_:x∈u.D.P){g:ℕ→ℝ}(hf:harvest s x g) :
    |s.v.chipV x s.i|  ≤ massB s.k.tokenH s.d:=by
   rw [←hf.matchesV]
   apply le_trans (abs_sum_le_sum_abs g _)
   apply le_trans (b:=∑ i∈ range s.Pn,massB s.k.prism s.d)
   · apply sum_le_sum
     intro i hi; have hh:= Seats.maxv (hf.limb i (mem_range.1 hi)); change |g i| ≤ massB s.k.prism (u.D.D s.a) at hh
     rwa [(Vessel.Basket.Sack.Ground.wages (s := s))] at hh
   simp only [sum_const,card_range,nsmul_eq_mul]
   rw [mass_mul]
   refine le_of_eq ?_; congr 1; simp [Pn,MintV.rangeN,massB]

lemma console {x:ℕ}(hx:x∈u.D.P)(h:s.priorE x){g:ℕ→ℝ}(hf:harvest s x g):
    let _:=s.a; let v:=s.home x 0; let T:=s.k.sealR
    v.band s.wallet (s.h0) T (pasty s.k (I u) s.g) (s.v.actual s.k x (s.i+1)):=by
   intro a v T
   have hb:= Script.estimate u.r (I u) s.k s.g s.c
   let f:=chest (I u) s.k s.g
   let y:=s.v.actual s.k x (s.i+1)
   let k:=campk (I u)
   have ht:= hg.guest hx 0
   have hl:|y|  ≤  massB T v.d:=by rw [show v.d=s.d from (Vessel.Basket.Sack.Ground.wages (s := s))]; exact s.v.pays ..
   have hm:Chor k s.c s.τ v f y:=by
      unfold f chest; dsimp only; unfold y
      rw [OrbitV.actual,MintV.shore, ← show v.d=gap s.v.m s.i from (Vessel.Basket.Sack.Ground.wages (s := s))]
      apply ht.clips _ (ht.additions (Chor.byear (hg.waitsage hx h)) (hg.housing hx hf))
      let C:= scaleC k T v.l.x v.info
      have hc:C.v = massB T v.d:=scalen (stable_home ht.st) T
      rw [show s.k.roofX v.d = C.v from hc.symm]
      apply Chor.played ht.st ht.he (fun x _=>rfl)
      rw [hc,abs_of_pos (mass0 ..)]
   apply Amber.onQ k f T ht hm (show 1≤ s.c from by have:=hg.pawl;omega) ?_ hb.2.1 hl
   rw [show v.d=s.d from (Vessel.Basket.Sack.Ground.wages (s := s))]; exact Nat.add_le_add_left (Nat.mul_le_mul_right s.d hb.2.2) _

omit hg in
lemma pastlore {x}(h:s.priorE x): s.v.VoteM s.k x s.i :=by
    by_cases hz:s.i=0; intro j hj;omega
    obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero hz
    rw [hj]; exact (h j hj).plan
lemma advances {x:ℕ}(hx:x∈u.D.P)(h:s.priorE x){g:ℕ→ℝ}(hf:harvest s x g):s.v.Earn s.k s.i x:=by
    constructor
    · intro i hi; by_cases ht:s.i=i; rw [←ht]; exact (Vessel.Basket.Sack.Ground.total (s := s)) hx hf
      exact Vessel.Basket.Sack.Ground.pastlore h i (by omega)
    have hs:= hg.console hx h hf
    have he :s.c ≤ s.wallet:= (Script.estimate u.r (I u) s.k s.g s.c).1
    have hx0:u.smallQ s.a 0:=by
       change lb 0 ≤ u.eye.e*u.D.D s.a
       have hc:1 ≤ u.eye.e:=by have hk:=hg.hc.till.cost0; change _ ≤ u.eye.e at hk; unfold Bank.hx Bank.hu Bank.hi at hk; omega
       have hV:=hg.pro.well.1
       rw [lb_zero]; nlinarith
    exact Studio.scoreTicket hg.pro (by omega:(1:ℕ) ≤ 1) (by omega) hx0 (by have:=hg.pawl;omega)
                   hg.pay le_rfl hs hg.cargo

end
end ExactDerandomization.Vessel.Basket.Sack.Ground

end

section

namespace ExactDerandomization.Vessel.Ferry
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring
open Cambria Wear Blade Fort
noncomputable section
open scoped Classical
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
open Basket Basket.Sack Sleigh Gamut Slant ArcQ Rain.Census
variable (s:Sack u)
open Perch

namespace Wells
variable {s:Sack u}(he:Wells s)
include he
lemma cockpit (x:ℕ)(hx:x∈u.D.P)(h:s.priorE x):s.v.Earn s.k s.i x:=by
   obtain ⟨f,hf⟩:= he.harvests x hx; exact he.he.may.advances hx h hf
end Wells

end
end ExactDerandomization.Vessel.Ferry

end

section

namespace ExactDerandomization.Vessel
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring Sun
noncomputable section
open scoped Classical

variable {q w h:ℕ}
namespace Ma
lemma wealthy(k:MintV):
    let x:=reset (sourceP k) 0; x.tail ≤render k∧x.cost coal ≤render k∧coal ≤ render k∧
                          4 ≤ coal∧powder 100 ≤ coal∧ Bullet.roomS ≤ coal:=by
    intro x; have ha:4 ≤ coal∧powder 100 ≤ coal∧Bullet.roomS ≤coal:=
           ⟨Nat.le_add_left ..,by change powder 100 ≤ powder 100+_+4;omega,
              by change Bullet.roomS ≤ powder 100+_+4;omega⟩
    refine ⟨?_,?_,?_,ha⟩ <;> (change _ ≤ coal+x.tail+x.cost coal;omega)
end Ma
namespace OrbitV
variable {u:Line (q:=q) (w:=w) (h:=h)}
open Ma

namespace Counsel
variable {p:OrbitV u}{k:MintV} (he:p.Counsel k)
include he
omit he in
lemma due : u.D.D p.topE=1:= Vessel.OrbitV.Counsel.heightZ ..
omit he in
lemma working(x i:ℕ):
     (mature u.r.w).f u.x (Studio.stk u p.topE x i).info=decide p.works :=by
    let v:= (Studio.stk u p.topE x i)
    let q:= essence.f u.x v.info
    have hu:q= Foil.kit 17 (p.m,0) (bitV p.p) (enc (Print.issued p.dye)):=by
       change (dec (dec (enc ((_,_,_):Stool)):Stool).1:Crt)=_
       rw [Wire.eq]; exact Wire.eq _
    have hs:MV q=p.m:=by rw [hu]
    have hm:Age.styx q=bitV p.p:=by rw [hu]
    change decide (operateV u.w0 (MV q) (Age.styx q))=_
    simp only [decide_eq_decide]
    rw [hs,hm]
    unfold OrbitV.works Net.onQ operateV; rw [recovered]; simp only [decide_eq_true_eq];rfl
omit he in
lemma waltz {i:ℕ}(hi:i+1=Age.L p.m)(x:ℕ): brain.f u.x (Studio.stk u p.topE x 0).info=
     hole (p.channel 5 i) (hole 1 0):=by
    let B:= (Studio.stk u p.topE x 0)
    let q0:= essence.f u.x B.info
    have hu:q0= Foil.kit 17 (p.m,0) (bitV p.p) (enc (Print.issued p.dye)):=by
       change (dec (dec (enc ((_,_,_):Stool)):Stool).1:Crt)=_
       rw [Wire.eq]; exact Wire.eq _
    change hole (enc (stint q0 5 (lb (MV q0)-1))) _=_
    rw [hu,show lb (Age.MV _)-1=i from ?_]
    · rfl
    change Age.L p.m-1=i; omega

lemma zen(pC:render k ≤ u.v.slope){x:ℕ}(hx:x∈u.D.P):Standard (Home p x) (visc u) (Hpay p k):=by
   have ht:= he.unitV
   have hP:Hpay p k≤ u.D.H:=by
        have hl:= Studio.stayedC ht le_rfl pC; rwa [(Vessel.OrbitV.Counsel.due (p := p)),mul_one] at hl
   exact ⟨Studio.positioned ht hx 0 0,spanFilm (Studio.vital _ hP) ..⟩
lemma piecewise {i:ℕ}(hi:i+1=Age.L p.m)(pC:render k ≤ u.v.slope){x:ℕ}(hx:x∈u.D.P)
   (hh:p.Earn k i x):
   Chor (visc u) coal (Hpay p k) (Home p x) (sourceP k) (smooth (p.actual k x (i+1))):=by
   let b:=p.channel 5 i; have ht:= he.unitV
   have hd:u.D.D b=1∧ u.D.W b+1 ≤ u.D.W p.topE:= by
         change u.D.D (p.channel 5 i) =_∧ u.D.W (p.channel 5 i)+_≤u.D.W (p.channel 17 0)
         rw [Vessel.OrbitV.Counsel.heightZ, Vessel.OrbitV.Counsel.costZ,Vessel.OrbitV.Counsel.costZ];exact Age.endbirth hi (by decide) (by decide) (by decide)
   have hW:u.D.W b+u.D.D p.topE ≤ u.D.W p.topE:=by rw [(Vessel.OrbitV.Counsel.due (p := p))];exact hd.2
   have htB:Hpay p k ≤u.D.high b:=by have hw:= Studio.soonerC ht hW pC le_rfl; rwa [(Vessel.OrbitV.Counsel.due (p := p)),mul_one] at hw
   apply Arena.Song.Paint.between0 (he.zen pC hx)
   apply Chor.byear
   have h6:Bullet.roomS ≤ coal:=(wealthy k).2.2.2.2.2
   apply Bullet.clef u.D ht h6 hx hW (Vessel.OrbitV.Counsel.waltz hi x) htB
   rw [show u.D.D p.topE=u.D.D b from (Vessel.OrbitV.Counsel.due (p := p)).trans hd.1.symm]
   exact hh.untilX

lemma liveF {i:ℕ}(hi:i+1=Age.L p.m)(pC:render k ≤ u.v.slope){x:ℕ}(hx:x∈u.D.P)
   (hs:p.works)(hh:p.Earn k i x):
    (Home p x).band (render k) (Hx p) 0 (shine k u.r u.v) (p.fwd0 x):=by
   have hc:=he.piecewise hi pC hx hh
   let H:= Hx p; let T:= Hpay p k
   let s:= Home p x
   let y:=p.actual k x
   obtain ⟨hp,hu'⟩:= hh
   obtain ⟨h1,h2,h3,h4,h5,h6⟩:= wealthy k
   have hu: 1 ≤ coal:=le_trans (by omega) h4
   apply Song.pinTrue (mature u.w0) ((Vessel.OrbitV.Counsel.working x 0).trans (decide_eq_true hs))
   have he1 :p.fwd0 x=smooth (y (i+1)):= by
             have he2:p.VoteM k x (Age.L p.m):=by rwa [←hi]
             rw [p.settle he2 hs he.till.saving.tested,hi]
   rw [he1]
   have hv:s.d=1:= (Vessel.OrbitV.Counsel.due (p := p))
   have hK:H+(reset (sourceP k) 0).tail*s.d≤T:=by
                rw [hv,mul_one]; exact Nat.add_le_add_left h1 _
   have hL: |smooth (y (i+1))| ≤ massB 0 s.d:=by
                 have hz:= unit_mem (y (i+1)); exact (abs_of_nonneg hz.1).le.trans (le_trans hz.2 (mass1 ..))
   exact Amber.onQ _ (sourceP k) _ (he.zen pC hx) hc hu hK h2 hL
lemma deadL(pC:render k ≤ u.v.slope){x:ℕ}(hx:x∈u.D.P)(hs:¬p.works):
    (Home p x).band (render k) (Hx p) 0 (shine k u.r u.v) (p.fwd0 x):=by
       apply Song.pinFalse (mature u.w0) ((Vessel.OrbitV.Counsel.working x 0).trans (decide_eq_false hs))
       have hh:p.fwd0 x=0:= by
         unfold fwd0 forecast current; dsimp only; rw [ite_eq_right (show ¬Net.onQ u.plotM.gap p.m (p.p.key u.plotM)=true from hs)]
       obtain ⟨h1,h2,h3,h4,h5,h6⟩:= wealthy k
       have hu: 1 ≤ coal:=le_trans (by omega) h4
       rw [hh]
       exact flex (steam _ _ (he.zen pC hx) (show powder 100 ≤ coal from h5)) hu h3 (Nat.le_add_right ..)
lemma smallC :u.smallQ p.topE 0:=by
       change lb 0 ≤ u.eye.e*u.D.D _
       have hc:= he.till.cost0
       rw [lb_zero,(Vessel.OrbitV.Counsel.due (p := p)),mul_one]
       exact le_trans (by unfold Bank.hx Bank.hu Bank.hi; omega) hc
lemma lever (pC:render k ≤ u.v.slope)
   (hs:Studio.Parcel u p.topE (promptV k u.r u.v)){x:ℕ}
   (hQ:(Home p x).band (render k) (Hx p) 0 (shine k u.r u.v) (p.fwd0 x)):
   u.D.Voice p.topE x (hole 1 0) (Hx p) 0 (p.fwd0 x):=by
       have hx:= wealthy k
       have h2:2 ≤ render k:=le_trans (show 2 ≤ coal from le_trans (by omega) hx.2.2.2.1) hx.2.2.1

       have hp:= Studio.scoreTicket (u:=u) (f:=fun _=>shine k u.r u.v) he.unitV
                (o:=1) (m:=1) (by omega) (by omega) he.smallC h2 pC le_rfl hQ hs

       simpa only [Nat.zero_mul] using hp
lemma knownEnd (pC:render k ≤ u.v.slope)
   (hs:Studio.Parcel u p.topE (promptV k u.r u.v))
   (h:p.works → ∀ i:ℕ,i+1=Age.L p.m → ∀ x∈u.D.P,p.Earn k i x):
   p.FEnd:=by
       intro x hx
       apply he.lever pC hs
       by_cases ht0:p.works
       · let i:=Age.L p.m-1
         have he0:i+1=Age.L p.m:=by unfold i Age.L;omega
         exact he.liveF he0 pC hx ht0 (h ht0 _ he0 x hx)
       exact he.deadL pC hx ht0
end Counsel
end OrbitV
end
end ExactDerandomization.Vessel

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
namespace Codex
variable (p:MintV)(r:Rock q w h)(v:Tags)
lemma liable (ht: sump p r v ≤ v.slope):Paying p r v:=by
    unfold sump at ht
    constructor <;>omega

lemma enacted (t:ℕ) (e:r.w.Proof):∃ p v κ, Fortune r p v κ ∧ v.extra=t:=by
    obtain ⟨p,hp⟩:= Bank.greenUp (r:=r) e
    let x:=hx p r
    let B:=bootC r
    let κ:=100 + lb capD +100*x+r.w.p.K
    let A:=1000*κ^2
    let f(s):Tags:=⟨x,A,s,t,B,0⟩
    let b:=max 6 (10*x)
    let k:=sump p r (f 0) + A+b
    have ht:sump p r (f k)=sump p r (f 0):=rfl
    have hh:sump p r (f k)≤k:=by rw [ht]; exact le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
    have ha:A ≤ k:= le_trans (Nat.le_add_left ..) (Nat.le_add_right ..)
    exact ⟨p,f k,κ,⟨liable _ _ _ hh,⟨hp,le_rfl,le_rfl⟩,(show b ≤ k from Nat.le_add_left ..),
                  ⟨(by unfold κ;omega),(by unfold κ;omega),by change 100*x≤κ; unfold κ;omega⟩,le_rfl,ha,(by unfold κ;omega)⟩,rfl⟩
end Codex

variable {u:Line (q:=q) (w:=w) (h:=h)}

namespace TrustQ
variable {p:MintV}{k:ℕ}(he:TrustQ u p k)
include he
lemma owns(v:Fabric u)(hp:v.Good):Stone.Rector v p:=⟨he.plan.t0,he.chart,hp⟩
lemma ownsV(v:OrbitV u)(hp:v.estate):v.Counsel p:=⟨he.chart,hp,he.plan.t0⟩
lemma grants(v:Fabric u):v.Mantle k:=by
    have hh:=he.plan
    refine ⟨he.chart,hh.earth0.1,hh.earth0.2.1,hh.earth0.2.2,hh.boom,hh.city,?_⟩
    intro i hi; exact le_trans (le_trans (lb_le_inc i) (Nat.succ_le_of_lt hi)) hh.cargo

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

lemma pearlV (v: OrbitV u)(i j:ℕ)(h:u.D.active (v.channel i j))(hz:i≠0)(he1:∀ k,k=2∨k=4∨k=10∨k=11∨k=15→i≠k):
   Studio.Parcel u (v.channel i j) (Codex.produce p u.r u.v i):=
      he.pearls h (Age.cpos _) (show (uphold (v.channel i j)).1=i from by simp [uphold,OrbitV.channel,vecL,clr,Foil.kit]) hz he1

lemma insures (v:Fabric u)(h:v.Good): Pond.Books p v k:=by
    have H:=he.plan.funds
    refine ⟨he.owns v h,he.grants v,H.h6,H.h7,?_,?_⟩
    · rw [he.scripted,he.stock]; rfl
    rw [he.scripted,he.stock];rfl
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
lemma ruddy(v:Fabric u) {k}(h:v.t.main=true)(hp:v.t.tag=.score k):redV (bitR v.t):=by
   unfold redV bitR; rw [h,hp]; exact ⟨rfl,rfl⟩
lemma haze (v:OrbitV u)(a i:ℕ):(uphold (v.channel a i)).1=a:=by
   simp [uphold,OrbitV.channel,vecL,clr,Foil.kit]

namespace Covenant
variable {p:MintV} {k:ℕ}(h0:TrustQ u p k)
include h0
omit h0 in
lemma mute {a:ℕ}(_:u.D.active a)(hk:a≠0)(j:ℕ)(hQ:(uphold a).1=j)
    (hh:¬ (j=1∨j=3∨j=9∨j=12∨j=14)) :
    u.D.Ears0 a:=Shift.free u hk hQ (fun i t=>by unfold taps colorQ omegaQ;omega) (by omega)

lemma fandom (w:Fabric u)(i j:ℕ)(h:u.D.active (w.c i j))(hp:Covenant u p (w.c i j)):
    u.D.Ears0 (w.c i j):=by
   have hs:=h0.chart
   have hf:= hs.rent h
   obtain ⟨h1,h2,h3,h4⟩:= ((Line.Chart.courseR (u := u)) w.dye).1 h
   have hz:w.Good:= ⟨h1,h4⟩
   have hc : i=1∨i=3∨i=9 → w.activeR:=by
       intro he
       apply w.workR.2
       rcases h3.2 with hk|hk; exact hk.2
       omega
   have hh:i=1∨i=3→j<Age.L w.m:=by
       intro hi; rwa [Period,ite_eq_left (by unfold Brole;omega)] at h2
   have hh':i≥9→j=0:=by
       intro hi; rw [Period,ite_eq_right (by unfold Brole;omega)] at h2; omega
   by_cases h:i=1
   · subst i; apply Shift.earsTag u w 1 j (by omega)
     intro x hx i hi
     obtain ⟨b,hb,_⟩:=hp.θ w hz (hc (by omega)) j (hh (by omega)) rfl x hx
     exact ⟨_,hb.found.next i hi⟩
   by_cases h':i=3
   · subst i; apply Shift.earsTag u w 3 j (by omega)
     intro x hx i hi
     obtain ⟨b,hb,_⟩:=hp.φ w hz (hc (by omega)) j (hh (by omega)) rfl x hx
     exact ⟨_,hb.found.next i hi⟩
   by_cases hT:i=9
   · have ht:=hh' (show 9 ≤ i from by omega)
     subst i; subst j
     obtain ⟨f,he⟩:=hp.T0 w hz (hc (by omega)) rfl
     exact Shift.terminal u w p f he
   by_cases hR:i=12
   · have ht:=hh' (show 9 ≤ i from by omega)
     subst i;subst j
     have hk:w.govern=true:=by
        apply (glacial w).1
        have hm:=h3.2
        unfold Bob at hm; grind
     apply Shift.court u w hf
     intro i hi; by_cases hQ:w.activeR
     · obtain ⟨f,tb,h1,h2⟩:=hp.ψ w hz hQ hk rfl
       have hc:1 ≤ clim u.w0.p:=by unfold clim; omega
       exact ⟨_,(h2.guide 0 (mem_range.2 (Nat.zero_lt_succ _)) i hi 1 Nat.zero_lt_one hc).2.1⟩
     exact ⟨_,Line.Fabric.desert12 i hz hQ hf hs h0.capdraw⟩
   by_cases hU:i=14
   · have ht:=hh' (show 9 ≤ i from by omega)
     subst i;subst j
     obtain ⟨f,he⟩:=hp.R0 w hz rfl
     exact Shift.eventE u w p f he
   apply mute ‹u.D.active (w.c i j)› (Age.cpos _) i (Stone.roleR ..)
   omega

lemma orchard {a:ℕ}(h:Covenant u p a)(he:u.D.active a):u.D.Ears0 a:=by
    by_cases hk:a=0
    · subst a; exact Shift.basic u h0.chart
    rcases (Line.Chart.parse (u := u)) he hk with ⟨P,m,i,j,w,rfl⟩|⟨P,m,i,j,w,rfl⟩
    · exact fandom h0 (⟨P,m,w⟩:Fabric u) i j he h
    let f:OrbitV u:=⟨m,P,w⟩
    apply mute he hk i (haze f ..)
    have h4:= (((Line.Chart.courseV (u := u)) w).1 he).2.2.1.2; omega
end Covenant

namespace Promised
variable {p:MintV}{i:ℕ}(hg:Promised u p i)
include hg
lemma seeking:u.D.Heard i:=fun _ he hi _=> (hg _ he hi).ear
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

lemma deputed (v:Fabric u)(h:Promised u p (v.c 12 0))(he: v.Good)(hu:v.activeR)(hp:v.govern=true):
    CeilingR p v:=by
       obtain ⟨f,hf⟩:=hr.earlierT v 12 h he hu (by omega) (by omega)
       have hs:=hr.crownC v he hp
       obtain ⟨g,hg⟩:= Line.Fabric.tribunal (hf.secure false) (hr.grants v) he hs h.seeking hu hr.plan.funds.h5 hr.capdraw
       exact ⟨f,g,hf,hg⟩

lemma starR (v:Fabric u)(h:Promised u p (v.c 13 0))(he:v.Good)(hu:v.activeR)(hp:v.govern=true):
     Pond.TracedR v:=by
       obtain ⟨f,hf⟩:=hr.earlierT v 13 h he hu (by omega) (by omega)
       have hq:=hr.insures v he
       exact hq.echoR hf (hq.iris.midUnits hu _ _ (Or.inr ⟨rfl,Or.inr ⟨rfl,(glacial v).2 hp⟩⟩)) h.seeking

lemma staE (v:Fabric u)(h: Promised u p (v.c 16 0))(he:v.Good)
   (hk:v.t.main = true) (hh:∃ k,v.t.tag=.score k):
     Pond.TracedE p v:=by
       obtain ⟨i,hi⟩:=hh
       have hq:=hr.insures v he
       obtain ⟨f,hf⟩:= ((TrustQ.promiseE h (show 5< (14:ℕ) by omega) (by omega) (by omega)
                                      (hq.iris.endUnits _ (Or.inl rfl)).stage).old.R0 v he rfl)
       exact hq.echoE hf (hq.iris.endUnits _ (Or.inr (Or.inr (Or.inr ⟨rfl,ruddy v hk hi⟩)))) h.seeking

open Gyre Gyre.OrbitR
open Gyre.OrbitR.Prism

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
open Elect
namespace TrustQ
variable {p:MintV}{k:ℕ}(ht:TrustQ u p k)
include ht
open Ferry Basket
lemma sunken(v:OrbitV u) (i:ℕ)(hi:i<Age.L v.m)(hv:v.estate)(he:v.works):
     Ferry.TorchE (bread p v i):=by
        let s:= bread p v i
        have hs:= ht.ownsV v hv
        have hx:=hs.pred0 hi he
        have hz:s.wallet+s.c ≤ u.v.slope:= ht.plan.funds.h9
        refine ⟨⟨hs,he,hi,le_trans (Nat.le_add_right ..) hz,?_,ht.pearlV v 5 i hx.stage (by omega)
                                                                                          (by intro i;omega)⟩,rfl,hz,rfl⟩
        have hh:=GoodF.estimated p u.r u.v; have hl:GoodF.hour p u.r≤ s.c:=hh.2.2.1
        have hM:=Cambria.Era.billed u.r; have hM0:Cambria.Era.tariff u.r ≤ s.c:=le_trans (Nat.le_add_right ..) hl
        exact ⟨hM.2.2.trans hM0,hM.1.trans hM0,hM.2.1.trans hM0⟩

lemma relicV(v:OrbitV u)(i:ℕ)(hi:i<Age.L v.m)(hv:v.estate)(he:v.works)
   (hh:Promised u p (v.channel 5 i)):Ferry.Wells (bread p v i):=by
      have hb:=ht.sunken v i hi hv he
      have hp:= hb.may.hc
      have hc:= hp.pred0 hi he
      refine ⟨hb,?_,?_,?_⟩
      · intro a ha hV
        have hj:=ht.ownsV a ha
        have hs:FullV u p (a.channel 17 0):=by
           apply hh.sooner hj.unitV.stage _ hc
           rw [show u.D.D (v.channel 5 i)=gap v.m i from Vessel.OrbitV.Counsel.heightZ ..,
             show u.D.W (v.channel 5 i)=Age.weight v.m 5 i from Vessel.OrbitV.Counsel.costZ ..,Vessel.OrbitV.Counsel.costZ]
           exact Age.renewal (show a.m+slackT v.m 5 i ≤ v.m from hV)
        exact hs.old.ε a ha rfl
      · intro a ha hV
        have hj:=(ht.owns a ha).endUnits _ (Or.inl (show (14:ℕ)=14 from rfl))
        exact (hh.sooner hj.stage ((Vessel.OrbitV.Counsel.foreign (v := v)) a hV _ _) hc).old.R0 a ha rfl
      intro a ha hV ht' ho
      obtain ⟨j,hj⟩:=ho
      have hx:= (ht.owns a ha).endUnits 16 (Or.inr (Or.inr (Or.inr ⟨rfl,ruddy a ht' hj⟩)))
      exact (hh.sooner hx.stage ((Vessel.OrbitV.Counsel.foreign (v := v)) a hV _ _) hc).old.IN a ha ht' ⟨j,hj⟩ rfl

lemma treasuryV (v:OrbitV u) (i:ℕ)(hi:i<Age.L v.m)(hv:v.estate)(he:v.works)
   (hh:Promised u p (v.channel 5 i)) (x:ℕ)(hx:x∈u.D.P):
    v.Earn p i x:=by
       have hb:= ht.relicV v i hi hv he hh
       have hp:=ht.ownsV v hv
       apply hb.cockpit x hx
       intro j hj
       change i=j+1 at hj; have hk:j<Age.L v.m:=by omega
       have hm:u.D.W (v.channel 5 j)+u.D.D (v.channel 5 i) ≤ u.D.W (v.channel 5 i):=by
            rw [Vessel.OrbitV.Counsel.costZ,Vessel.OrbitV.Counsel.heightZ,Vessel.OrbitV.Counsel.costZ,hj]
            exact Age.oldpay (by omega) (by decide) (by decide)
       have ha:=hh.sooner (hp.pred0 hk he).stage hm (hp.pred0 hi he)
       exact ha.old.ζ v hv he j hk rfl x hx

lemma auraV (v:OrbitV u)(hv:v.estate)(h:Promised u p (v.channel 17 0)):
    v.FEnd:=by
       have hs:=ht.ownsV v hv
       have hx:=hs.unitV
       apply hs.knownEnd ht.plan.funds.he (ht.pearlV v 17 0 hx.stage (by omega)
                                                                        (by intro i;omega))
       intro hb j hj
       have hi:j<Age.L v.m:=by omega
       have hm:u.D.W (v.channel 5 j)<u.D.W (v.channel 17 0):=by
            rw [Vessel.OrbitV.Counsel.costZ,Vessel.OrbitV.Counsel.costZ]
            exact (Age.endbirth hj (by decide) (by decide) (by decide)).2
       exact (h _ (hs.pred0 hi hb).stage hm).old.ζ v hv hb j hi rfl

lemma earned {a:ℕ}(h:Promised u p a):
    Covenant u p a := by
       refine ⟨fun v hp he i hi hm=> ht.stara v i hp he hi (hm.symm ▸ h),
               fun v hp he i hi hm=> ht.starb v i hp he hi (hm.symm ▸ h),
               fun v hp he hm=> ht.stard v hp he (hm.symm ▸ h),
               fun v hp he hQ hm=> ht.deputed v (hm.symm ▸ h) hp he hQ,
               fun v hp he hQ hm=> ht.starR v (hm.symm ▸ h) hp he hQ,
               fun v hp hm=> ht.terrarium v hp (hm.symm ▸ h),
               fun v hp hx he hm=> ht.staE v (hm.symm ▸ h) hp hx he,
               fun v he hp i hj hm=> ht.treasuryV v i hj he hp (hm.symm ▸ h),
               fun v hp hm=> ht.auraV v hp (hm.symm ▸ h)⟩
/-- full version closure. -/
theorem coverage (u0:ℕ) (hx:u.D.active u0):
    FullV u p u0:=by
      have hh (j:ℕ):∀ i,u.D.W i=j→ u.D.active i→FullV u p i:=by
         induction j using Nat.strong_induction_on with
         | h j ih=>
           intro i hi he
           have hp:Promised u p i:= fun b hb hx=> ih _ (hi ▸hx) b rfl hb
           have hg:=ht.earned hp
           have hm:= ht.chart.chamber he hp.seeking fun b hb hx _=> (hp b hb hx).wick
           exact ⟨hg,hm,Covenant.orchard ht hg he⟩
      exact hh _ u0 rfl hx

end TrustQ
end
end ExactDerandomization.Umbra

end

section

namespace ExactDerandomization.Umbra
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Night Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Vessel Gamut
noncomputable section
open scoped Classical
variable {q w h:ℕ}
open Elect
namespace Scope
variable (p:MintV) (r:Rock q w h) (v:Tags)

lemma cosmosK:Kn (cosmos r):=by
   have hp:= r.BKn (α:=ℕ)
   let s:=(hp.tuple (hp.tuple (Kn.fix ((0,0):Rill.History)))).tuple (Kn.fix ((5,0,false):ChoiceX))
   exact Kn.wash.comp ((Kn.fix _).tuple (((topK _ hp).tuple (Kn.fix _)).tuple (s.tuple Kn.identity)))
lemma UK {α}[Wire α]:Kn (fun x (_:α)=>U r v x):=by
    have hf:Kn (fun x (_:α)=>(2:ℕ)^charge v.slope (planets r x) (T r v x)):=by
         convert ((stationK r v (α:=α)).power v.slope).times (upclock r (v.slope*v.slope)) using 1
         all_goals try with_reducible_and_instances rfl
         ext x a; rw [← pow_mul,← pow_add]; congr 1; unfold charge; ring
    exact (Night.fRockK r v).add hf
lemma studyK(t): Kn (study r v t):=by
    let a := Kn.wash.comp ((cosmosK r).tuple (Kn.fix (hole 1 0)))
    let q:=Kn.wash.comp (a.tuple (Kn.fix t))
    have hp:= Kn.wash.comp ((r.campK (α:=ℕ)).tuple (Kn.fix clearG))
    exact ((UK r v).tuple q).tuple ((Kn.fix 0).tuple hp)
lemma shake {f:PT Grid.Job Site}(hf:Kn f):Kn (solve r v f):=by
    have hs(j:ℕ):Kn (dustF r v f j):=by
       induction j with
       | zero=>have hh:dustF r v f 0=fun _ _=>0:=by ext; simp [dustF]
               exact hh ▸ Kn.fix _
       | succ j ih=>
          have he:= (Kn.unpack (α:=ℤ)).comp (hf.comp (studyK r v j)).left
          convert ih.plusZ (he.prodZ (Kn.fix ((2:ℤ)^(6-j)))) using 1
          all_goals try with_reducible_and_instances rfl
          ext x a;unfold dustF; rw [sum_range_succ]; rfl
    exact (hs 7).topNat

namespace Sane
variable {r:Rock q w h} {p:MintV}{v:Tags}{k:ℕ} (he:Sane r p v k)
include he
omit he in
lemma stableQ (x:Word) (s:Pool (r.n x)):
   let u:=Dscope p r v x
   let P:=Page p r v x s
   P.m=u.limitM ∧ P.estate:=by
       intro u P
       exact ⟨rfl,le_rfl,(r.matter0 x).reachesB⟩
lemma swept(x:Word): TrustQ (Dscope p r v x) p k:=⟨he.funds,rfl,he.proofM x⟩
lemma suiteV(x:Word)(s:Pool (r.n x)):
    (Dscope p r v x).D.Suite (stalkC r x s) :=
     ((he.swept x).ownsV (Page p r v x s) ((stableQ (r := r) (p := p) (v := v)) x s).2).unitV

lemma calend (x:Word)(s:Pool (r.n x)):
    6 ≤ (Dscope p r v x).D.high (stalkC r x s):=by
      let u:= Dscope p r v x
      let a:= stalkC r x s; let D:=u.D
      have hz := he.suiteV x s
      have hm :D.W a ≤ planets r x:= by
           have ht:=he.proofM x
           exact Orbit.licensedW _ ((Line.Chart.auth (u := u) a).1 hz.stage)
      have hs:= he.stake
      change 6  ≤  T r v x-v.slope*D.W a
      have hh:=Nat.mul_le_mul_left v.slope hm
      rw [T]; rw [Nat.mul_add]; omega

lemma money0 (x:Word)(s:Pool (r.n x)) (i:ℕ)(hi:i ≤ 6):
   let u:= Dscope p r v x; let Q:= request r x (r.printid x s) i
   (2:ℕ)^(u.D.F.meter Q) ≤ U r v x ∧ u.D.F.limit ≤ U r v x:=by
      intro u Q
      have hs:=he.proofM x; let a:=stalkC r x s
      have h0:=he.suiteV x s
      have hm:u.D.W a ≤ planets r x:= Orbit.licensedW _ ((Line.Chart.auth (u := u) a).1 h0.stage)
      have ht:i ≤ T r v x:=cap_time r v x u.prog a i (hi.trans (he.calend ..))
      refine ⟨le_trans (b:=(2:ℕ)^charge v.slope (planets r x) (T r v x)) ?_ (Nat.le_add_left ..),
                                                                Nat.le_add_right ..⟩
      apply Nat.pow_le_pow_right (by omega)
      rw [h0.shape.rateC]
      rw [show u.D.l.book Q=⟨u.D.W a,i⟩ from h0.shape.bookB _ _ _]
      unfold charge; dsimp only; change v.slope*i+v.slope*v.slope*u.D.W a ≤_; gcongr

lemma bells0 (x:Word)(s:Pool (r.n x))(hS:r.P.Space){
   f:PT Grid.Job Site}(hf:Agent f r p v):
       let m:=r.matter0 x
       let Z:=m.oracleV s m.i
       |(dustF r v f 7 x (r.printid x s):ℝ)- (2:ℝ)^6*Z| ≤ 2:=by
       intro m Z
       let u:= Dscope p r v x; let a:=stalkC r x s; let D:=u.D
       let P:=Page p r v x s
       have hv:=he.suiteV x s
       have hs:=he.proofM x
       have hZ : m.i ∈ u.D.P:=by
            have hh:=hs.sc
            have hq:= hh.ids (r.B x) le_rfl (m.origin hS)
            exact mem_range.2 ((mem_range.1 hq).trans (by change r.n x < r.n x+1; omega))
       have hk:P.FEnd:= ((he.swept x).coverage a hv.stage).old.ε P ((stableQ (r := r) (p := p) (v := v)) x s).2 rfl
       obtain ⟨w,hb,hP⟩:= hk m.i hZ
       have ht:Checked w Z (u.D.high a):=by
            change Checked w (Z/(2:ℝ)^0) (u.D.high a) at hb; simpa only [pow_zero,div_one] using hb
       have h6 :6 ≤ u.D.high a := he.calend x s
       have hh:dustF r v f 7 x (r.printid x s)=w 6:=by
            unfold dustF; rw [←sumsign w 6]; apply sum_congr rfl
            intro i hi; have hi0:i≤6:=Nat.le_of_lt_succ (mem_range.1 hi)
            have heE:= hP i (hi0.trans h6) Dome.clearG u.D.cleared
            have hv:= he.money0 x s i hi0
            have hp:=hf hv.1 hv.2 heE
            have hl: f x (study r v i x (r.printid x s))=(enc (dsign w i), Dome.glove Dome.clearG m.i):=by
                 unfold study shield; rw [r.camps x]; exact hp
            unfold chop0; rw [hl]; dsimp only; rw [dec_round]
       rw [hh]; exact ht.2 _ h6
end Sane

end Scope
end
end ExactDerandomization.Umbra

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_Equality
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
A fixed-precision deterministic estimator and the equality L = RL = BPL.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Umbra
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Night Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Vessel Gamut
noncomputable section
open scoped Classical
variable {q w h:ℕ}
open Elect

namespace Scope.Sane

lemma shard (t:ℝ)(z:ℤ)(hp:in01 t)(hz:|(z:ℝ) - (2:ℝ)^6*t|≤2):
    |((min 64 z.toNat:ℕ):ℝ)/64-t|≤1/32:=by
      have h:=abs_le.1 hz; obtain ⟨h1,h2⟩:=hp
      have he:(2:ℝ)^6=64:=by norm_num
      rw [he] at h
      apply abs_le.2
      by_cases hc : z<0
      · have hh:(z:ℝ)<0:=by exact_mod_cast hc
        have hm:z.toNat=0:=by omega
        rw [hm,min_eq_right (by omega),Nat.cast_zero,zero_div];constructor <;> linarith
      have hm:(z:ℝ)=(z.toNat:ℝ):=by exact_mod_cast (show z= (z.toNat:ℤ) by omega)
      by_cases hs:z.toNat<64
      · rw [min_eq_right hs.le]; constructor<;>linarith
      have hh:64 ≤ z.toNat:= le_of_not_gt hs
      have hh':(64:ℝ) ≤ z.toNat:=by exact_mod_cast hh
      rw [min_eq_left hh]
      push_cast; constructor<;>linarith

lemma plump (r:Rock q w h) (x:Word) (s: Pool (r.n x)) :
      let m:=r.matter0 x
      in01 (m.oracleV s m.i):=by
      intro m
      let u:= m.view
      unfold Matter.oracleV forecast current;dsimp only
      split
      · unfold Peek.activeV; unfold Axis.color
        split;exact unit_mem _; exact ⟨le_rfl,by norm_num⟩
      exact ⟨le_rfl,by norm_num⟩

theorem delivered (r:Rock q w h)(p:MintV)(v:Tags){k:ℕ} (hs:Sane r p v k)(hS:r.P.Space):
   ∃ f:PT ℕ ℕ, Kn f ∧ ∀ (x:Word) (s:Pool (r.n x)),
                        let m:=r.matter0 x
                        |r.survey f x s-m.oracleV s m.i| ≤ 1/32:=by
   obtain ⟨f,hf,h⟩:=realization (prog0 p r v)
   exact ⟨solve r v f,shake r v hf,
          fun x s=> shard _ _ (plump r x s) (hs.bells0 x s hS (show Agent f r p v from h))⟩

end Scope.Sane

/-- One deterministic estimator works for every input and every finite sampling environment,
with additive error at most `1 / 32` for the normalized oracle value. -/
theorem fixed_precision_estimator_oai (r:Rock q w h)(e:r.w.Proof)(hp:6 ≤ r.pad)(he:e.T.bank≤Est.box r.pad)(hS:r.P.Space):
    ∃ f:PT ℕ ℕ, Kn f ∧ ∀ (x:Word) (s:Pool (r.n x)),
                        let m:=r.matter0 x
                        |r.survey f x s-m.oracleV s m.i| ≤ 1/32:=by
    obtain ⟨p,v,k,h1,h2⟩:=Codex.enacted r 6 e
    have h: Scope.Sane r p v k:=⟨h1,h2.ge,fun x=>⟨⟨e,r.prompts e hp he x⟩,h1.coast0⟩⟩
    exact Scope.Sane.delivered r p v h hS
end
end ExactDerandomization.Umbra

end

end OAI
end

theorem solution : type_of% @OAI.ExactDerandomization.Umbra.fixed_precision_estimator_oai := @OAI.ExactDerandomization.Umbra.fixed_precision_estimator_oai
