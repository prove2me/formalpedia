-- Prove2me | solution 1 for OAI.ExactDerandomization.exact_logarithmic_space_derandomization
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T16:53:04.44159+00:00
-- url     : https://prove2.me/submissions/03e3edf9-74c1-40c8-a6cd-7ac456ec11e4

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
import Theorems.hex_06.hex_ab.Thm_OAI_ExactDerandomization_Net_Quest_contents
import Theorems.hex_52.hex_94.Thm_OAI_ExactDerandomization_Umbra_fixed_precision_estimator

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
attribute [-instance] _root_.OAI.ExactDerandomization.Est.Spray.instDecidableBusy _root_.OAI.ExactDerandomization.Grain.Print.instSubsingletonSaltOfNatNat _root_.OAI.ExactDerandomization.Est.s_one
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

lemma fourth_nn (x) : 0≤ fourth x := Real.sqrt_nonneg _
lemma fourth_four {x : ℝ} (h : 0≤x) : fourth x^4=x := by
  rw [fourth,show 4=2*2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt h]
lemma four_fourth {x : ℝ} (h : 0≤x) : fourth (x^4)=x := by
  unfold fourth; rw [show 4=2*2 from rfl,pow_mul,Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq h]

lemma Ic.lip {c f} (h : Ic c f) : Lip c f := by
 intro x y; rcases le_total x y with h1|h1
 · obtain ⟨e,g⟩ := h x y h1
   rwa [abs_of_nonneg (sub_nonneg.mpr e),abs_of_nonneg (sub_nonneg.mpr h1)]
 obtain ⟨e,g⟩ := h y x h1
 rw [abs_of_nonpos (sub_nonpos.mpr e),abs_of_nonpos (sub_nonpos.mpr h1)]
 linarith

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

lemma rising_ic {a b : ℝ} (h:a<b) : Ic (8/(b-a)) (rising a b) := by
  have ht : 0<b-a := sub_pos.mpr h
  intro x y he
  obtain ⟨eh,eg⟩ := fade_ic ((x-a)/(b-a)) ((y-a)/(b-a)) (by gcongr)
  refine ⟨eh,?_⟩
  unfold rising
  convert eg using 1 <;> first | rfl | ring
lemma rising_bot {a b x : ℝ} (h:a<b) (e:x≤a) : rising a b x=0 :=
  fade_bot (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 e) (sub_nonneg.2 (le_of_lt h)))
lemma rising_top {a b x : ℝ} (h:a<b) (e:b≤x) : rising a b x=1 :=
  fade_top (by apply (le_div_iff₀ (sub_pos.2 h)).mpr; linarith)
lemma rising_mem (a b x) : in01 (rising a b x) := fade_mem _

lemma shoulder_ic (A W : ℝ) (e : 0<W) : Ic 5 (shoulder A W) := by
  intro x y he
  obtain ⟨h,h'⟩ := icUnitFour ((x-A)/W) ((y-A)/W) (by gcongr)
  dsimp at h h'
  have hu := mul_le_mul_of_nonneg_left h (le_of_lt e)
  have hv : W * (smooth ((y-A)/W)^4-smooth ((x-A)/W)^4) ≤ 4*(y-x) := by
    calc _ ≤ W*(4*((y-A)/W - (x-A)/W)) := mul_le_mul_of_nonneg_left h' (le_of_lt e)
         _ = _ := by field_simp <;> ring
  unfold shoulder
  constructor
  · exact add_le_add hu (max_le_max_left _ (by linarith))
  · rcases le_total 0 (x-A-W) with hg|hg <;> rcases le_total 0 (y-A-W) with hs|hs <;>
      simp [hg,hs] <;> linarith

lemma shoulder_bot {A W x} (h:0<W) (he:x≤A) : shoulder A W x=0 := by
  have ht : (x-A)/W≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [shoulder,smooth,ht,show x-A-W≤0 from by linarith]

lemma shoulder_spec (A W x) (h:0<W) :
    max 0 (x-A-W) ≤ shoulder A W x ∧ shoulder A W x ≤ max 0 (x-A) := by
  constructor
  · unfold shoulder; exact le_add_of_nonneg_left (by positivity)
  rcases le_total x A with ht|ht
  · rw [shoulder_bot h ht]
    exact le_max_left _ _
  unfold shoulder
  rw [max_eq_right (show 0≤ x-A from by linarith)]
  rcases le_total W (x-A) with he|he
  · rw [max_eq_right (show 0≤x-A-W from by linarith)]
    have hs : 1≤ (x-A)/W := by rw [le_div_iff₀ h]; linarith
    unfold smooth; rw [max_eq_right (by linarith), min_eq_left hs]; linarith
  · have hs : in01 ((x-A)/W) := ⟨by apply div_nonneg <;> linarith, by rw [div_le_iff₀ h]; linarith⟩
    rw [smooth,max_eq_right hs.1,min_eq_right hs.2,max_eq_left (show x-A-W≤0 from by linarith),add_zero]
    have H := pow_le_pow_of_le_one hs.1 hs.2 (show 1≤ (4:ℕ) by omega)
    calc _ ≤ W*((x-A)/W)^1 := mul_le_mul_of_nonneg_left H (le_of_lt h)
         _ = _ := by field_simp

lemma fourth_mono : Monotone fourth := fun _ _ h=>Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)
lemma fourth_pos {x : ℝ} (h : 0<x) : 0<fourth x := Real.sqrt_pos.2 (Real.sqrt_pos.2 h)

lemma fourth_mul {x y : ℝ} (h : 0≤x) : fourth (x*y)=fourth x*fourth y := by
  simp only [fourth, Real.sqrt_mul h,Real.sqrt_mul (Real.sqrt_nonneg x)]

/-- For increasing cutoffs it suffices to explicitly bound the root in
the part close to the zero threshold. -/
lemma join_inc {t a b : ℝ} {f : ℝ → ℝ} (ha : 0≤a) (hb : 0≤b)
    (l : ∀ x y, x≤y → y≤t → f x ≤ f y ∧ f y-f x≤a*(y-x))
    (r : ∀ x y, x≤y → t≤x → f x ≤ f y ∧ f y-f x≤b*(y-x)) :
    Ic (a+b) f := by
  intro x y he
  rcases le_total y t with h|h
  · obtain ⟨hs,ht⟩ := l x y he h
    exact ⟨hs,by nlinarith⟩
  rcases le_total t x with e|e
  · obtain ⟨hs,ht⟩ := r x y he e
    exact ⟨hs,by nlinarith⟩
  obtain ⟨h1,h2⟩ := l x t e le_rfl
  obtain ⟨h3,h4⟩ := r t y h le_rfl
  exact ⟨le_trans h1 h3,by nlinarith⟩

lemma rise_root {c t a : ℝ} {f : ℝ→ℝ} (h : Ic c f) (hp : 0<f t)
    (ha : 0≤a) (hc : 0 < c)
    (hl : ∀ x y, x≤y → y≤t → fourth (f x)≤fourth (f y) ∧
                        fourth (f y)-fourth (f x)≤a*(y-x)) :
    ∃ c' : ℝ, 0 < c' ∧ Ic c' (fun x=>fourth (f x)) := by
  let v:=fourth (f t)
  have hv : 0<v := fourth_pos hp
  let b:=c/v^3
  have h0 : 0<b := by unfold b; positivity
  refine ⟨a+b,by linarith,join_inc ha (le_of_lt h0) hl (fun x y he hg=>?_)⟩
  obtain ⟨h1,h2⟩ := h x y he
  have hx: f t≤f x := (h t x hg).1
  let u:= fourth (f x)
  let z:= fourth (f y)
  have hu : v ≤ u := fourth_mono hx
  have hz : u ≤ z := fourth_mono h1
  have hs : v^3 ≤ z^3+z^2*u+z*u^2+u^3 := by
    have e := pow_le_pow_left₀ (le_of_lt hv) hu 3
    have hh : 0<u := lt_of_lt_of_le hv hu
    have he : 0<z := lt_of_lt_of_le hh hz
    exact le_trans e (le_add_of_nonneg_left (by positivity))
  have e1 : u^4=f x := fourth_four (by linarith)
  have e2 : z^4=f y := fourth_four (by linarith)
  refine ⟨hz,?_⟩
  change z-u ≤ c/v^3*(y-x)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hs (show 0≤z-u by linarith)]

lemma fade_root : ∃ c : ℝ, 0 < c ∧ Ic c (fun x=>fourth (fade x)) := by
  let u := fourth (1/2)
  have hu : 0<u := fourth_pos (by norm_num)
  have ht : 0< fade (1/2) := by unfold fade smooth; norm_num
  refine rise_root fade_ic ht (a:=u*2) (by positivity) (by norm_num) ?_
  intro x y he ht
  have hl (x) (h : x≤1/2) : fourth (fade x)=u*smooth (2*x) := by
    rw [fade_low h,show smooth (2*x)^4/2=1/2*smooth (2*x)^4 by ring,
        fourth_mul (by norm_num),four_fourth (unit_mem _).1]
  rw [hl x (le_trans he ht),hl y ht]; obtain ⟨h1,h2⟩ := unit_ic (2*x) (2*y) (by linarith)
  constructor <;> nlinarith

lemma rising_root {a b : ℝ} (h : a<b) :
    ∃ c:ℝ, 0 < c ∧ Lip c (fun x=>fourth (rising a b x)) ∧
                         Lip c (fun x=>fourth (1-rising a b x)) := by
  obtain ⟨c,hc,e⟩ := fade_root
  have ek := e.lip
  let u (x : ℝ) := (x-a)/(b-a)
  have he (x y) : c*|u y-u x|=c/(b-a)*|y-x| := by
    rw [show u y-u x=(y-x)/(b-a) by unfold u; ring, abs_div, abs_of_pos (sub_pos.2 h)]
    ring
  refine ⟨c/(b-a),div_pos hc (sub_pos.2 h),fun x y=>?_,fun x y=>?_⟩
  · rw [← he]; exact ek (u x) (u y)
  · change |fourth (1-fade (u y))-fourth (1-fade (u x))|≤_
    rw [← fade_symm,←fade_symm,← he]
    have ht := ek (1-u x) (1-u y)
    rwa [show 1-u y-(1-u x)=-(u y-u x) by ring,abs_neg] at ht

lemma shoulder_root (A W) (e : 0<W) :
    ∃ c:ℝ,0 < c ∧ Ic c (fun x=>fourth (shoulder A W x)) := by
  have H : 0< shoulder A W (A+W) := by
    have he : A+W-A=W := by ring
    unfold shoulder smooth; rw [he,div_self (ne_of_gt e)]
    simpa using e
  have hp := fourth_pos e
  refine rise_root (shoulder_ic A W e) H (a:=fourth W/W) (by positivity) (by norm_num) ?_
  intro x y hx hy
  have hl (x) (h : x≤A+W) :
       fourth (shoulder A W x)=fourth W*smooth ((x-A)/W) := by
    unfold shoulder
    rw [max_eq_left (show x-A-W≤0 by linarith),add_zero,
       fourth_mul (le_of_lt e),four_fourth (unit_mem _).1]
  rw [hl x (le_trans hx hy),hl y hy]
  obtain ⟨h1,h2⟩ := unit_ic ((x-A)/W) ((y-A)/W) (by gcongr)
  refine ⟨by nlinarith,?_⟩
  have ht := mul_le_mul_of_nonneg_left h2 (le_of_lt hp)
  calc _ ≤ _ := show fourth W*smooth ((y-A)/W)-fourth W*smooth ((x-A)/W) ≤
             fourth W*(1*((y-A)/W-(x-A)/W)) by rw [← mul_sub]; exact ht
       _ = _ := by ring

end
end ExactDerandomization.Analysis

end

section

/-! Basic finite averages in the statistical analysis. -/
namespace ExactDerandomization
namespace Analysis
noncomputable section
open Finset

variable {α β : Type}

variable [Fintype α] [Fintype β]

lemma av_mulc (x : ℝ) (f : α → ℝ) : av (fun i=> f i*x) = av f *x := by
  simpa only [mul_comm x] using av_cmul x f
lemma av_sub (f g : α → ℝ) : av (fun i=>f i-g i)=av f-av g := by
  simp only [av,avs,sum_sub_distrib,sub_div]
lemma av_div (f : α → ℝ) (x : ℝ) : av (fun i=> f i/x) = av f/x := by
  simp only [div_eq_mul_inv,av_mulc]

lemma av_nonneg (f : α → ℝ) (h : ∀ i, 0≤f i) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun i _=>h i) (Nat.cast_nonneg _)

lemma av_swap (f : α → β → ℝ) : av (fun i=> av (f i))=av (fun j=> av (fun i=> f i j)) := by
  simp only [av,avs,← sum_div]
  rw [sum_comm]
  ring

lemma av_sum {γ : Type} (s : Finset γ) (f : γ → α → ℝ) :
    av (fun i=>∑ j∈s, f j i) = ∑ j∈s,av (f j) := by
  simp only [av,avs,← sum_div]
  rw [sum_comm]

lemma av_equiv (e : α ≃ β) (f : β → ℝ) : av (fun i=> f (e i)) = av f := by
  simp only [av,avs,card_univ,Fintype.card_congr e]
  rw [Fintype.sum_equiv e _ f fun i=>rfl]
lemma av_perm (e : Equiv.Perm α) (f : α → ℝ) : av (fun i=> f (e i))=av f :=
  av_equiv e f
lemma av_prod (f : α × β → ℝ) : av f = av (fun a=> av (fun b=> f (a,b))) := by
  simp only [av,avs,card_univ,Fintype.card_prod,Nat.cast_mul,← sum_div]
  rw [Fintype.sum_prod_type]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma av_const [Nonempty α] (c : ℝ) : av (fun _ : α=> c) = c := by
  simp [av,avs,Fintype.card_pos.ne']
lemma av_zero : av (fun _ : α=> (0:ℝ)) = 0 := by simp [av,avs]

lemma av_card [Nonempty α] (f : α → ℝ) :
    (Fintype.card α : ℝ)*av f = ∑ i,f i := by rw [mul_comm]; simp [av,avs,Fintype.card_pos.ne']

variable [Nonempty α]

lemma av_sq_le (f : α → ℝ) : av f ^2 ≤ av (fun i=>f i^2) := by
  let c := av f
  have h := av_nonneg (fun i=> f i^2 - (2*c*f i)+c^2) (fun i=>by nlinarith [sq_nonneg (f i-c)])
  rw [av_add, av_sub, av_const,av_cmul] at h
  dsimp [c] at h <;> nlinarith

lemma av_four_le (f : α → ℝ) : av f ^4 ≤ av (fun i=>f i^4) := by
  calc av f ^4 = (av f^2)^2 := by ring
       _ ≤ (av (fun i=>f i^2))^2 := pow_le_pow_left₀ (sq_nonneg _) (av_sq_le f) _
       _ ≤ av (fun i=>(f i^2)^2) := av_sq_le _
       _ = _ := by simp only [pow_succ, pow_zero] <;> ring_nf

lemma var2_sum (f : α → ℝ) : var2 f = av (fun i=> f i^2) - av f^2 := by
  unfold var2
  have he (i : α) : (f i-av f)^2=f i^2-(2*av f)*f i+(av f)^2 := by ring
  simp only [he,av_add,av_sub,av_const,av_cmul]
  ring

lemma var2_best (f : α → ℝ) (z : ℝ) : var2 f ≤ av (fun i=>(f i-z)^2) := by
  rw [var2_sum]
  have he (i : α) : (f i-z)^2=f i^2-2*z*f i+z^2 := by ring
  simp only [he,av_add,av_sub,av_cmul,av_const]
  nlinarith [sq_nonneg (av f-z)]

lemma var2_pair (f : α → ℝ) :
   av (fun i=> av (fun j=> (f i-f j)^2)) = 2*var2 f := by
  have h (i j : α) : (f i-f j)^2=f i^2-(2*f i)*f j+f j^2 := by ring
  simp only [h,av_add,av_sub,av_cmul,av_const,av_mulc,var2_sum]
  ring

lemma pair_four (f : α → ℝ) (h : av f=0) :
    av (fun i=> f i^4) ≤ av (fun i=> av (fun j=> (f i-f j)^4)) := by
  apply av_mono; intro i
  have he := av_four_le (fun j=>f i-f j)
  simpa only [av_sub,av_const,h,sub_zero] using he

end
end Analysis
end ExactDerandomization

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Square

variable {n : ℕ} [NeZero n]

lemma cab (i : ZMod n) : ‖c i‖ = 1 := Circle.norm_coe _
lemma csq (i : ZMod n) : normSq (c i)=1 := by rw [← Complex.sq_norm,cab]; norm_num
lemma cconj (i : ZMod n) : conj (c i)=c (-i) := by
  have hi : c i * c (-i) = 1 := by rw [c,c,← AddChar.map_add_eq_mul]; simp
  have ht := mul_conj (c i)
  rw [csq, Complex.ofReal_one] at ht
  exact mul_left_cancel₀ (by intro h; simp [h] at hi) (ht.trans hi.symm)

lemma ortho (x : T n) : ∑ k : T n, e k x = if x=0 then (order n:ℂ) else 0 := by
  have h (a : ZMod n) : ∑ k, c (k*a) = if a=0 then (n:ℂ) else 0 := by
    simp only [c,AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar _)]
    split <;> simp_all
  have hi (a b : ZMod n) : e (a,b) x=c (a*x.1)*c (b*x.2) := AddChar.map_add_eq_mul _ _ _
  rw [Fintype.sum_prod_type]
  simp only [hi,← mul_sum,← sum_mul,h]
  rcases x with ⟨a,b⟩
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [ha,hb,T,order,Prod.ext_iff]

lemma cross (x y : T n) : ∑ k : T n, e k x * conj (e k y) =
    if x=y then (order n:ℂ) else 0 := by
  have hi (k : T n) : e k x * conj (e k y) = e k (x-y) := by
    simp only [e,cconj,c,← AddChar.map_add_eq_mul]
    congr 1
    unfold dot; simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
  simp only [hi,ortho,sub_eq_zero]

lemma parse (f : T n → ℂ) :
    ∑ k, normSq (hat f k) = order n * ∑ x, normSq (f x) := by
  apply Complex.ofReal_injective
  simp only [ofReal_sum,ofReal_mul,ofReal_natCast,← mul_conj]
  have he (k) : hat f k*conj (hat f k) =
       ∑ x, ∑ y, (e k x * conj (e k y)) * (f x*conj (f y)) := by
    simp only [hat, map_sum,map_mul]; rw [sum_mul]; simp only [mul_sum]; congr! 2; ring
  simp only [he]
  rw [sum_comm]
  rw [mul_sum]
  apply sum_congr rfl; intro i _
  rw [sum_comm]; simp_rw [← sum_mul,cross] <;> simp

lemma hat_sub (f g : T n → ℂ) (k) :
    hat (fun i=> f i-g i) k = hat f k-hat g k := by simp [hat,mul_sub,sum_sub_distrib]

lemma hat_shift (f : T n → ℂ) (y k : T n) :
    hat (fun x=> f (x+y)) k = e k (-y) * hat f k := by
  have he (x : T n) : e k x = e k (-y)*e k (x+y) := by
    simp only [e,c,← AddChar.map_add_eq_mul]
    congr 1
    simp only [dot,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add] <;> ring
  calc hat (fun x=> f (x+y)) k = ∑ x, e k (-y)*(e k (x+y)*f (x+y)) := by
         unfold hat; apply sum_congr rfl; intro x _
         rw [← mul_assoc,← he]
       _ = _ := by
         rw [← mul_sum]
         congr 1
         exact Fintype.sum_equiv (Equiv.addRight y) _ _ fun i=> rfl

lemma e_shear (b) (d : ZMod n) (x y : T n) :
    e (shear (!b) (-d) x) (shear b d y)=e x y := by
  unfold e; congr 1; cases b <;> simp [dot,shear] <;> ring

lemma hat_sh (f : T n → ℂ) (b : Bool) (d : ZMod n) (k) :
    hat (fun i=> f (shear b d i)) k = hat f (shear (!b) (-d) k) := by
  exact Fintype.sum_equiv (shPerm b d) _ _ fun x => by simp only [shPerm,Equiv.coe_fn_mk,e_shear]

lemma allmass (f : T n→ℝ) :
    ∑ k, mass f k = (order n:ℝ)^2*av (fun i=> (f i)^2) := by
  unfold mass
  rw [parse,pow_two,mul_assoc,av_card]
  simp [sq]

lemma at0 (f : T n→ℝ) :
    mass f 0 = (order n:ℝ)^2*(av f)^2 := by
  unfold mass
  have he : hat (fun i=> (f i:ℂ)) 0 = ↑(∑ i, f i) := by simp [hat,e,c,dot]
  rw [he, ← av_card]
  simp [sq]

lemma vnonzero (f : T n→ℝ) :
    ∑ k, (if k=0 then 0 else mass f k) = (order n:ℝ)^2*var2 f := by
  have he (k) : (if k=0 then 0 else mass f k) = mass f k-(if k=0 then mass f k else 0) := by
    split <;> simp_all
  simp only [he,sum_sub_distrib,allmass,var2_sum]
  simp [at0] <;> ring

lemma pos_threshold : 0<threshold := by
  have hp:=Real.pi_pos
  have h := Real.strictAntiOn_cos (show (0:ℝ)∈ Set.Icc 0 Real.pi by constructor <;> linarith)
      (show Real.pi/8∈ Set.Icc 0 Real.pi by constructor <;> linarith) (show 0<Real.pi/8 by linarith)
  rw [Real.cos_zero] at h
  unfold threshold; linarith

lemma far_threshold (i : ZMod n) (h : ¬ near i) :
    threshold ≤ normSq (c (-i)-1) := by
  rw [normSq_sub,csq]
  simp only [map_one,mul_one]
  let t := 2*Real.pi* (lift i:ℝ)/n
  have he : c (-i) = Complex.exp (-(t:ℂ)*I) := by
    have H := ZMod.stdAddChar_coe (N:=n) (-lift i)
    simp [lift] at H
    simp [t,c,lift,H]; congr 1; ring
  have hr : (Complex.exp (-(t:ℂ)*I)).re = Real.cos t := by
    rw [Complex.exp_mul_I]; simp [← Complex.ofReal_cos]
  have hn : 0<(n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have hp := Real.pi_pos
  obtain ⟨h1,h2⟩ := ZMod.valMinAbs_mem_Ioc i
  unfold near at h; push Not at h
  have h3 : (n:ℝ) ≤ 16 * |(lift i:ℝ)| := by exact_mod_cast h
  have h1' : -(n:ℝ)< (lift i:ℝ)*2 := by exact_mod_cast h1
  have h2' : (lift i:ℝ)*2 ≤ (n:ℝ) := by exact_mod_cast h2
  have hh : |t| = 2*Real.pi* |(lift i:ℝ)| /n := by
    simp [t,abs_mul,abs_div,abs_of_nonneg (le_of_lt hp),abs_of_nonneg (le_of_lt hn)]
  have hu : |t| ≤ Real.pi := by
    rw [hh,div_le_iff₀ hn]; cases le_total 0 (lift i:ℝ) with
    | inl w=>rw [abs_of_nonneg w]; nlinarith
    | inr w=>rw [abs_of_nonpos w]; nlinarith
  have hl : Real.pi/8≤|t| := by rw [hh,le_div_iff₀ hn]; nlinarith
  have hz := Real.cos_le_cos_of_nonneg_of_le_pi (show 0≤Real.pi/8 by linarith) hu hl
  have hnz : Real.cos |t| = Real.cos t := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  rw [hnz] at hz
  rw [he,hr]
  unfold threshold; linarith

end Square
end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Finset
variable {α β γ : Type}

lemma samesq (a b : ℝ) (h : 0≤a*b) :
    (a-b)^4 ≤ 4*(a^2-b^2)^2 ∧
      (a^2-b^2)^2 ≤ 2*(a-b)^2*(a^2+b^2) := by
  have : 0 ≤ (a-b)^2*(a*b) := by positivity
  constructor <;> nlinarith [(show 0≤ (a-b)^4 by positivity)]

lemma oppsq (a b : ℝ) (h : a*b≤0) :
    (a-b)^4 ≤ 4*(a^2+b^2)^2 ∧
      (a^2+b^2)^2 ≤ 2*(a-b)^2*(a^2+b^2) := by
  have : (a-b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a+b)]
  have hc : a*b*(a^2+b^2)≤0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
  constructor <;> nlinarith [sq_nonneg (a^2+b^2),sq_nonneg (a-b)]

lemma signedsq (a b : ℝ) :
    (a-b)^4 ≤ 4*(a*|a|-b*|b|)^2 ∧
      (a*|a|-b*|b|)^2 ≤ 2*(a-b)^2*(a^2+b^2) := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg ha,abs_of_nonneg hb]
    simpa only [sq] using samesq a b (mul_nonneg ha hb)
  · rw [abs_of_nonneg ha,abs_of_nonpos hb]
    simpa [sq] using oppsq a b (mul_nonpos_of_nonneg_of_nonpos ha hb)
  · rw [abs_of_nonpos ha,abs_of_nonneg hb]
    have e := oppsq a b (mul_nonpos_of_nonpos_of_nonneg ha hb)
    constructor <;> linarith [e.1,e.2]
  · rw [abs_of_nonpos ha,abs_of_nonpos hb]
    have e := samesq a b (mul_nonneg_of_nonpos_of_nonpos ha hb)
    constructor <;> linarith [e.1,e.2]

lemma signedsq_eps (A a b : ℝ) (h : 0≤A) :
    32*A*(a*|a|-b*|b|)^2 ≤ a^4+b^4+2048*A^2*(a-b)^4 := by
  have he := mul_le_mul_of_nonneg_left (signedsq a b).2 (show 0≤32*A by positivity)
  nlinarith [sq_nonneg (a^2-32*A*(a-b)^2),sq_nonneg (b^2-32*A*(a-b)^2)]

lemma even4 (a b : ℝ) :
    ((a+b)/2)^4 + (a-b)^4/16 ≤ (a^4+b^4)/2 := by nlinarith [sq_nonneg (a^2-b^2)]

variable [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ]

/-- L4 Poincare via L2 on signed-squares. -/
lemma e4 {G : Family γ α} {C : ℝ} (hC : 1≤C) (h : expands G C)
    (f : α → ℝ) (ef : av f=0) :
    let A := C*Fintype.card γ
    mass4 f ≤ 1024*A^2 * av (fun j : γ=>energy 4 f (G j)) := by
  let A := C*(Fintype.card γ)
  have hA : 0 ≤ A := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  let g i := f i*|f i|
  have h1 : mass4 f ≤ 8*var2 g := by
    have he (i j : α) : (f i-f j)^4 ≤ 4*(g i-g j)^2 := (signedsq (f i) (f j)).1
    have hu : av (fun i=> av (fun j=> (f i-f j)^4)) ≤
         av (fun i=> av (fun j=>4*(g i-g j)^2)) := av_mono (fun i=> av_mono (he i))
    simp only [av_cmul,var2_pair] at hu
    have hh := pair_four f ef
    unfold mass4; linarith
  have h2 : mass4 f ≤ 8*A*av (fun j=>energy 2 g (G j)) := by
    have H := h g
    unfold energies at H
    rw [← av_card] at H
    dsimp only [A] <;> linarith
  have h3 (j : γ) :
      32*A* energy 2 g (G j) ≤ mass4 f+mass4 f+2048*A^2*energy 4 f (G j) := by
    have he : av (fun i=>32*A*(g (G j i)-g i)^2) ≤
         av (fun i=> f (G j i)^4 + f i^4 +2048*A^2*(f (G j i)-f i)^4) :=
      av_mono fun i=> signedsq_eps A _ _ hA
    rw [av_cmul,av_add,av_add,av_cmul,
      show av (fun i=>f (G j i)^4) = _ from
        av_perm (G j) (fun i=>f i^4)] at he
    exact he
  have hu := av_mono (f:=fun j=>32*A* energy 2 g (G j)) (g:=fun j =>
                 mass4 f+mass4 f+2048*A^2*energy 4 f (G j)) h3
  simp only [av_add, av_cmul, av_const] at hu
  dsimp; dsimp only [A] at h2 hu
  linarith

omit [Nonempty α] in
lemma K_av (G : Family γ α) (f : α → ℝ) : av (lazyK G f)=av f := by
  unfold lazyK
  rw [av_swap]
  simp only [av_div,av_add]
  have e (j : γ) := av_perm (G j) f
  simp only [e,av_const]
  ring

omit [Nonempty α] in
lemma K_dec (G : Family γ α) (f : α → ℝ) :
    mass4 (lazyK G f) + (av fun j=>energy 4 f (G j))/16 ≤ mass4 f := by
  have H : av (fun i=> (lazyK G f i)^4) ≤ av (fun i=> av (fun j=> ((f (G j i)+f i)/2)^4)) :=
    av_mono fun i=> av_four_le (fun j=> (f (G j i)+f i)/2)
  have e (j : γ) :
     av (fun i=>((f (G j i)+f i)/2)^4) + energy 4 f (G j)/16 ≤ mass4 f := by
    have hi := av_mono (f:=fun i=> ((f (G j i)+f i)/2)^4 + (f (G j i)-f i)^4 /16)
        (g:=fun i=> (f (G j i)^4+f i^4)/2) (fun i=> even4 _ _)
    rw [av_add,av_div,av_div,av_add,show av (fun i=>f (G j i)^4) = _ from
           av_perm (G j) (fun i=>f i^4)] at hi
    unfold energy mass4
    linarith
  unfold mass4
  rw [av_swap (fun i j=> ((f (G j i)+f i)/2)^4)] at H
  have he := av_mono (f:=fun j : γ=> av (fun i=>((f (G j i)+f i)/2)^4) +
                   energy 4 f (G j)/16) (g:=fun _=> mass4 f) e
  rw [av_add,av_div,av_const] at he
  dsimp only [mass4] at *
  linarith

lemma loss_bounds (hC : 1≤ C) :
    0 < loss γ C ∧ loss γ C < 1 := by
  have h : (1:ℝ) ≤ Fintype.card γ := by exact_mod_cast Fintype.card_pos
  have h' : 1 ≤ C * Fintype.card γ := by nlinarith
  unfold loss
  have h0 : 1 < 16384 * (C * ↑(Fintype.card γ)) ^ 2 := by nlinarith
  constructor
  · exact inv_pos.mpr (by linarith)
  · exact inv_lt_one_of_one_lt₀ h0

lemma K_shrink {G : Family γ α} (hC : 1≤ C) (h : expands G C)
    (f : α → ℝ) (ef : av f=0) : mass4 (lazyK G f) ≤ (1-loss γ C)*mass4 f := by
  have h1 := K_dec G f
  have h2 := e4 hC h f ef
  set V := av (fun j : γ=>energy 4 f (G j))
  set A := C*↑(Fintype.card γ)
  change mass4 f ≤ 1024*A^2*V at h2
  change _ ≤ (1-(16384*A^2)⁻¹) * mass4 f
  have hA : 0 < A := mul_pos (by linarith)
    (Nat.cast_pos.mpr Fintype.card_pos)
  have he : (16384*A^2)⁻¹ * mass4 f ≤ V/16 := by
    field_simp
    linarith
  linarith

lemma walk_mix {G : Family γ α} (hC : 1 ≤ C) (h : expands G C) (f : α → ℝ)
    (d : ℕ) :
    mass4 (fun i=> walk G f d i-av f) ≤ (1-loss γ C)^d * (16*mass4 f) := by
  let g := fun i=> f i-av f
  have eg : av g=0 := by simp [g,av_sub,av_const]
  have eg1 : mass4 g ≤16*mass4 f := by
    have hz (i : α) : (f i-av f)^4 ≤ 8*(f i^4 + av f^4) := by
      have hs := even4 (f i) (av f)
      linarith [(show 0≤ ((f i+av f)/2)^4 by positivity)]
    have H := @av_mono α _ _ _ (show (fun i=>(f i-av f)^4) ≤
                    (fun i=>8*(f i^4+av f^4)) from hz)
    simp only [av_cmul,av_add,av_const] at H
    dsimp only [g,mass4]
    linarith [av_four_le f]
  have he (d : ℕ) :
      mass4 (walk G g d) ≤ (1-loss γ C)^d * (16*mass4 f) ∧
          av (walk G g d)=0 ∧ walk G g d = fun i=>walk G f d i-av f := by
    induction d with
    | zero => simpa only [pow_zero,one_mul,walk] using And.intro eg1 ⟨eg,rfl⟩
    | succ d ih =>
      obtain ⟨e1,e2,e3⟩ := ih
      refine ⟨?_,?_,?_⟩
      · rw [walk,pow_succ']
        exact le_trans (K_shrink hC h _ e2)
          (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left e1 (show 0 ≤ 1-loss γ C from sub_nonneg.2 (le_of_lt (loss_bounds hC).2)))
      · rw [walk,K_av,e2]
      · funext i
        simp only [walk,lazyK,e3,av_div,av_add,av_sub,av_const]
        ring
  obtain ⟨h1,h2,h3⟩ := he d
  rwa [← h3]

end
end ExactDerandomization.Analysis

end

section

/-!
Uniform affine mixing input for the paper, part 1: an elementary Fourier
proof of a square torus gap. Additional permutations of an external
coordinate are permitted during shear moves. This provides the needed
finite statement without assuming a property-(T) result.
-/
namespace ExactDerandomization.Analysis.Square
noncomputable section
open Finset Complex

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma lift_zero (a : ZMod n) : lift a=0 ↔ a=0 := ZMod.valMinAbs_eq_zero _

lemma swing_near (x y : ZMod n) (a : Bool) (h : near x) (e : near y) :
    lift (x + (amount a:ZMod n) * y) = lift x + amount a * lift y := by
  rw [lift, ZMod.valMinAbs_spec]
  constructor
  · simp [lift]
  · simp only [Set.mem_Ioc]
    unfold near at h e
    have h1:= le_abs_self (lift x); have h2:= neg_le_abs (lift x)
    have h3:= le_abs_self (lift y); have h4:= neg_le_abs (lift y)
    cases a <;> dsimp [amount] <;> omega

lemma squash (x y : ℤ) (a : Bool) (h : |y| ≤ |x|) (e : x ≠ 0) :
    |x| < |y+amount a*x| ∧ decide ((y+amount a*x > 0)=(x>0))=a := by
  obtain ⟨h0,h1⟩ := abs_le.1 h
  rcases e.lt_or_gt with w|w
  · rw [abs_of_neg w] at *
    cases a <;> simp [amount,lt_abs] <;> omega
  · rw [abs_of_pos w] at *
    cases a <;> simp [amount,lt_abs] <;> omega

lemma ping {k : T n} {b : Shears} (h : core k) (hb : sector k=b.1) :
    let v := move b k
    v≠0 ∧ (!sector v)=b.1 ∧ signcode v=b.2 := by
  rcases k with ⟨x,y⟩; obtain ⟨hk,hx,hy⟩ := h
  have he : ¬(lift x=0 ∧ lift y=0) := by
    intro h; apply hk; simp [lift_zero x |>.1 h.1,lift_zero y |>.1 h.2]
  rcases b with ⟨b,s⟩
  cases b
  · simp only [sector, decide_eq_false_iff_not] at hb
    have hv : lift y ≠ 0 := by intro hy; simp [hy] at hb
    have hg := squash (lift y) (lift x) s (by omega) hv
    change (x+_,y)≠0 ∧ _
    refine ⟨fun h=>hv ((lift_zero y).2 (congrArg Prod.snd h)),?_⟩
    simp only [move,shPerm,shear,sector,Equiv.coe_fn_mk,signcode,Bool.not_false,
       swing_near x y s hx hy]
    constructor
    · simp [le_of_lt hg.1]
    · simpa only [eq_comm (a:=(lift y > 0))] using hg.2
  · simp only [sector, decide_eq_true_eq] at hb
    have hv : lift x ≠ 0 := by
      intro h
      simp [h] at hb
      apply he ⟨h,(lift_zero y).mpr ?_⟩
      simpa only [lift_zero] using hb
    have hg := squash (lift x) (lift y) s hb hv
    change (x,y+_)≠0 ∧ _
    refine ⟨fun h=>hv ((lift_zero x).2 (congrArg Prod.fst h)),?_⟩
    simp only [move,shPerm,shear,sector,Equiv.coe_fn_mk,signcode,Bool.not_true,
        swing_near y x s hy hx]
    exact ⟨by simp [not_le.2 hg.1],hg.2⟩

lemma sqcompare (x y : ℂ) :
    2*normSq x ≤ 3*normSq y +6*normSq (y-x) := by
  simp only [normSq_apply, sub_re, sub_im]
  nlinarith [sq_nonneg (2*x.re-3*y.re), sq_nonneg (2*x.im-3*y.im)]

variable {α : Type} [Fintype α] [Nonempty α]
variable (F : α → T n → ℝ)
omit [Nonempty α] in
lemma ann (k) : 0 ≤ atoms F k := av_nonneg _ (fun _=> normSq_nonneg _)

omit [Nonempty α] in
lemma trial (k : T n) (b : Shears) (u : Equiv.Perm α) :
    2 * atoms F k ≤ 3 * atoms F (move b k) + 6*changed F b u k := by
  have he (i) : 2 * mass (F i) k ≤
            3 * mass (F (u i)) (move b k) +6*mass (changeF F b u i) k := by
    unfold changeF mass
    simp_rw [ofReal_sub]
    rw [hat_sub,hat_sh (fun j=>(F (u i) j:ℂ)) b.1 (-(amount b.2:ZMod n)) k,neg_neg]
    exact sqcompare _ _
  unfold changed atoms
  rw [← av_perm u (fun i=> mass (F i) (move b k))]
  rw [← av_cmul,← av_cmul,← av_cmul,← av_add]
  exact av_mono he

omit [Nonempty α] in
lemma deflect (u : Shears → Equiv.Perm α) :
    4 * ∑ k, (if core k then atoms F k else 0) ≤
       3 * ∑ k, (if k=0 then 0 else atoms F k) + 6 * ∑ b, ∑ k, changed F b (u b) k := by
  let ok (k : T n) b := core k ∧ sector k=b
  classical
  let dirsum k b := if ok k b then atoms F k else 0
  let back k b s := if (!sector k)=b ∧ signcode k=s ∧ k≠0 then atoms F k else 0
  have ev (b s : Bool) : 2 * ∑ k, dirsum k b ≤
        3 * ∑ k, back k b s + 6*∑ k, changed F (b,s) (u (b,s)) k := by
    let m : Equiv.Perm (T n) := move (b,s)
    rw [← Fintype.sum_equiv m (fun k=>back (m k) b s) (fun k=>back k b s) (fun _=>rfl),
       mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro k hk
    by_cases h : ok k b
    · have hg := ping (b:=(b,s)) h.1 h.2
      have hp : (!sector (m k))=b ∧ signcode (m k)=s ∧ m k≠0 :=
        ⟨hg.2.1,hg.2.2,hg.1⟩
      unfold dirsum back; rw [ite_eq_left h,ite_eq_left hp]; exact trial F k _ _
    · simp only [dirsum,h,ite_false, if_false,mul_zero]
      have ht : 0≤back (m k) b s := by unfold back; split; apply ann; rfl
      have hx : 0 ≤ changed F (b,s) (u (b,s)) k := ann _ _
      linarith
  have ea : (∑ b : Shears, 2 * ∑ k, dirsum k b.1) ≤
      ∑ b : Shears, (3 * ∑ k, back k b.1 b.2 + 6*∑ k, changed F b (u b) k) :=
     sum_le_sum fun b _ => ev b.1 b.2
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_comm, sum_comm (f:=fun (b : Shears) k=>back k b.1 b.2)] at ea
  have hd (k : T n) : ∑ b : Shears, dirsum k b.1 = 2*(if core k then atoms F k else 0) := by
    rw [Fintype.sum_prod_type]
    cases hb : sector k <;> by_cases e : core k <;> simp [dirsum, ok, hb,e]
  have he (k : T n) : ∑ b : Shears, back k b.1 b.2 = if k=0 then 0 else atoms F k := by
    rw [Fintype.sum_prod_type]
    cases hb : sector k <;> cases hs : signcode k <;> by_cases h : k=0 <;> simp [back,hb,hs,h]
  simp only [hd, he,← mul_sum] at ea
  linarith

omit [Nonempty α] in
lemma disp_shift (b : Bool) (k : T n) :
    atoms (shifted F b) k = normSq (evalC b k-1)*atoms F k := by
  have he (i : α) :
       mass (shifted F b i) k = normSq (evalC b k-1)*mass (F i) k := by
    unfold shifted mass
    simp_rw [ofReal_sub]
    rw [hat_sub,hat_shift (fun j=>(F i j:ℂ)) (axial b) k]
    have ht : e k (-axial b)=evalC b k := by cases b <;> simp [evalC,e,dot,axial]
    simp only [ht]
    rw [← sub_one_mul]; exact map_mul _ _ _
  simp only [atoms, he,av_cmul]

omit [Nonempty α] in
lemma wings (k : T n) :
    threshold*((if k=0 then 0 else atoms F k)-(if core k then atoms F k else 0)) ≤
       ∑ b : Bool, atoms (shifted F b) k := by
  rw [Fintype.sum_bool]
  have h0 (b) := ann (shifted F b) k
  by_cases he : k=0
  · rw [ite_eq_left he]
    rw [ite_eq_right (show ¬core k from fun h=> h.1 he)]
    linarith [h0 true,h0 false]
  rw [ite_eq_right he]; split
  · linarith [h0 true,h0 false]
  · rename_i hv
    have hh : ¬ near k.1 ∨ ¬ near k.2 := by unfold core at hv; tauto
    have hz := ann F k
    simp only [sub_zero]
    rcases hh with hl|hr
    · have hw : threshold ≤ normSq (evalC true k - 1) := far_threshold _ hl
      linarith [mul_le_mul_of_nonneg_right hw hz, disp_shift F true k, h0 false]
    · have hw : threshold ≤ normSq (evalC false k - 1) := far_threshold _ hr
      linarith [mul_le_mul_of_nonneg_right hw hz, disp_shift F false k,h0 true]

lemma gapFuel_pos : 1< 6+4/threshold := by linarith [div_pos (show 0<(4:ℝ) by norm_num) pos_threshold]

omit [Nonempty α] in
lemma meanSqNN : 0 ≤ meanSq F := av_nonneg _ (fun _=> av_nonneg _ (fun _=>sq_nonneg _))

omit [Nonempty α] in
lemma packA :
    ∑ k, atoms F k = (order n:ℝ)^2 * meanSq F := by
  unfold atoms meanSq
  rw [← av_sum Finset.univ (fun k i=>mass (F i) k)]
  simp only [allmass,av_cmul]

omit [Nonempty α] in
/-- shear on chart large-first operates on first physical coordinate;
left action is simultaneous on any allowed external index. -/
lemma square_gap (u : Shears → Equiv.Perm α) :
    av (fun i=>var2 (F i)) ≤
        (6+4/threshold) * ((∑ b : Shears, meanSq (changeF F b (u b))) +
             ∑ b : Bool, meanSq (shifted F b)) := by
  have he : ∀ k:T n, (if k=0 then 0 else atoms F k) =
                        av fun i=>if k=0 then 0 else mass (F i) k := by
    intro k; split
    · next h=> simp only [av_zero]
    · rfl
  have hmain : ∑ k:T n, (if k=0 then 0 else atoms F k) =
       (order n:ℝ)^2*av (fun i=>var2 (F i)) := by
    simp only [he]
    rw [← av_sum Finset.univ (fun k i=>if k=0 then 0 else mass (F i) k)]
    simp only [vnonzero,av_cmul]
  have H:=deflect F u
  simp only [changed,hmain,packA,← mul_sum] at H
  have J := Finset.sum_le_sum (s:=(Finset.univ : Finset (T n))) fun k _ => wings F k
  rw [sum_comm (f:=fun (k:T n) b=> atoms (shifted F b) k),← mul_sum,sum_sub_distrib,hmain] at J
  simp only [packA,← mul_sum] at J
  set Tt := ∑ b:Bool, meanSq (shifted F b)
  set Ts := ∑ b:Shears, meanSq (changeF F b (u b))
  set Tl := ∑ k:T n, if core k then atoms F k else 0
  set L := av (fun i=>var2 (F i))
  let A := (order n:ℝ)^2
  have hA : 0 < A := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hp := pos_threshold
  have e1 : 4*Tl≤3*(A*L)+6*(A*Ts) := H
  have e2 : A*L - Tl ≤ A*Tt /threshold :=
     (le_div_iff₀ hp).2 (by rw [mul_comm]; exact J)
  have e3 : L ≤6*Ts+4/threshold*Tt := by
    apply le_of_mul_le_mul_left _ hA
    simp only [div_eq_mul_inv] at e2 ⊢ <;> linarith
  have et : 0 ≤ Tt := Finset.sum_nonneg fun b _=> meanSqNN _
  have es : 0 ≤ Ts := Finset.sum_nonneg fun b _=> meanSqNN _
  have er : 0 ≤4/threshold := by positivity
  nlinarith

end
end ExactDerandomization.Analysis.Square

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Finset

variable {α β γ : Type}
variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

lemma var2_decomp (f : α → ℝ) (z : ℝ) :
    av (fun i=> (f i-z)^2) = var2 f+(av f-z)^2 := by
  rw [var2_sum]
  simp only [sub_sq,av_add,av_sub,av_mulc,av_const,av_cmul]
  ring

lemma var2_prod (f : α × β → ℝ) :
    var2 f= av (fun i=>var2 (fun j=> f (i,j))) + var2 (fun i=> av (fun j=>f (i,j))) := by
  simp only [var2_sum,av_prod,av_sub]
  ring

omit [Nonempty α] in
lemma var2_project (f : α → β → ℝ) :
    var2 (fun i=> av (f i)) ≤ av (fun j=>var2 (fun i=>f i j)) := by
  let z j:= av (fun i=>f i j)
  have h (i : α) : (av (f i)-av z)^2≤ av (fun j=> (f i j-z j)^2) := by
    rw [← av_sub]; exact av_sq_le _
  have hz : av z = av (fun i=> av (f i)) := by dsimp only [z]; rw [← av_swap f]
  have he := av_mono (f:=fun i=> (av (f i)-av z)^2) (g:=fun i=> av (fun j=> (f i j-z j)^2)) h
  rw [hz,av_swap (fun i j=>(f i j-z j)^2)] at he
  exact he

omit [Nonempty α] in
/-- Product permutations and projection onto first factor. -/
lemma energy_project (f : α × β → ℝ) (p : Equiv.Perm α) (q : Equiv.Perm β) :
    energy 2 (fun i=> av (fun j=> f (i,j))) p ≤ energy 2 f (p.prodCongr q) := by
  unfold energy
  rw [av_prod]
  apply av_mono
  intro i
  change (av _-av _)^2 ≤ av (fun j : β=> (f (p i,q j)-f (i,j))^2)
  rw [← av_perm q (fun j=> f (p i,j)),← av_sub]
  exact av_sq_le _

variable [Zero α] [DecidableEq α]
variable [hp : Nonempty (Punc α)]

omit [Nonempty α] hp in
lemma punc_sum (f : α → ℝ) :
    ∑ i:Punc α, f i.val = ∑ a:α, if a=0 then 0 else f a := by
  simp_rw [show ∀ a, (if a=0 then 0 else f a) = if a≠0 then f a else 0 by intro a; grind]
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p:=fun a : α=>a≠0) (by simp) f]

omit hp in
lemma card_punc :
    Fintype.card (Punc α)+1 = Fintype.card α := by
  have ht := Fintype.card_pos (α:=α)
  simp [Punc]; omega

lemma av_insert (f : α → ℝ) (h : ∀ i, 0≤f i) :
    av (fun i:Punc α=> f i.val) ≤ 2*av f := by
  set N := (Fintype.card α:ℝ)
  set M := (Fintype.card (Punc α):ℝ)
  have hM : 1≤ M := by dsimp only [M]; exact_mod_cast (show 1 ≤ Fintype.card (Punc α) from Fintype.card_pos)
  have h1 : N=M+1 := by
    dsimp only [N,M]; exact_mod_cast (card_punc (α:=α)).symm
  have e : M*av (fun i:Punc α=> f i.val) ≤ N*av f := by
    dsimp only [N,M]; rw [av_card,av_card,punc_sum]
    apply sum_le_sum; intro i _
    split; apply h; exact le_rfl
  have he := av_nonneg f h
  nlinarith

lemma var_insert (f : α → ℝ) :
    var2 (fun i:Punc α=> f i.val) ≤2*var2 f :=
  le_trans (var2_best _ (av f))
       (av_insert (fun i=>(f i-av f)^2) (fun _=>sq_nonneg _))

lemma rows_ctrl (f : α → α → ℝ) :
    av (fun i:Punc α=>av fun j=> (f i j-ctr f)^2) ≤ 5*rows f+4*rows (switch f) := by
  let g (i:Punc α) := av fun j:Punc α=> f i j
  have hv : ctr f=av g := rfl
  have hi (i:Punc α) : av (fun j=> (f i j-ctr f)^2) ≤
        5*var2 (f i) + 2*(g i-ctr f)^2 := by
    rw [var2_decomp]
    let u : Punc α → ℝ := fun j=> av (f i)-f i j
    have hs := av_sq_le u
    have he : av (fun j:Punc α => u j^2) ≤ 2*var2 (f i) := by
      convert av_insert (fun j=> (f i j-av (f i))^2) (fun _=>sq_nonneg _) using 1
      all_goals try with_reducible_and_instances rfl
      congr 1
      ext j; dsimp [u] <;> ring
      rfl
    have hu : av u=av (f i)-g i := by simp [u,g,av_sub,av_const]
    rw [hu] at hs
    nlinarith [sq_nonneg (av (f i)+ctr f-2*g i)]
  have he := av_mono (f:=fun i:Punc α=>av fun j=> (f i j-ctr f)^2)
          (g:=fun i:Punc α=> 5*var2 (f i) + 2*(g i-ctr f)^2) hi
  rw [av_add,av_cmul,av_cmul,hv] at he
  have hs : var2 g ≤ 2*rows (switch f) := by
    refine le_trans (var2_project (fun (i : Punc α) (j:Punc α)=> f i j)) ?_
    unfold rows; rw [← av_cmul]
    exact av_mono fun j=>var_insert (switch f j.val)
  rw [hv]
  change _ ≤ 5 * rows f + 2 * var2 g at he
  linarith

omit [Fintype α] [Nonempty α] [DecidableEq α] in
lemma nonempty_punc : Nonempty (Punc (α×α)) := by
  obtain ⟨i,hi⟩ := hp
  exact ⟨⟨(i,i),by intro h; exact hi (congrArg Prod.fst h)⟩⟩

/-- Return normalization factors explicitly. -/
lemma punctured [Nonempty (Punc (α×α))] (f : α → α → ℝ) :
    (Fintype.card (Punc (α×α)):ℝ)*var2 (fun i : Punc (α×α)=> f i.val.1 i.val.2) ≤
      (Fintype.card (Punc α):ℝ)*Fintype.card α*(9 * (rows f + rows (switch f))) := by
  set M := (Fintype.card (Punc α):ℝ)
  set N := (Fintype.card α:ℝ)
  let z := ctr f
  have hz : ctr (switch f) = z := av_swap _
  let u x y := (f x y-z)^2
  let L := ∑ i : Punc α, ∑ j:α, u i.val j
  let R := ∑ j : Punc α, ∑ i:α, u i j.val
  have he : (Fintype.card (Punc (α×α)):ℝ)*var2 (fun i : Punc (α×α)=> f i.val.1 i.val.2) ≤ L+R := by
    refine le_trans (mul_le_mul_of_nonneg_left (var2_best _ z) (Nat.cast_nonneg _)) ?_
    rw [av_card]; dsimp only [L,R]
    change ∑ i : Punc (α × α), (fun j:α × α=>u j.1 j.2) i.val ≤ _
    rw [punc_sum (fun j : α×α=>u j.1 j.2),Fintype.sum_prod_type, punc_sum (fun i : α=>∑ j:α,u i j),
       punc_sum (fun j:α=>∑ i:α,u i j)]
    have eu (v:α → ℝ) (i : α) : (if i=0 then 0 else ∑ j,v j) =
          ∑ j, if i=0 then 0 else v j := by split <;> simp_all
    simp_rw [eu]
    nth_rw 3 [sum_comm]
    rw [←sum_add_distrib]
    apply sum_le_sum; intro i _
    rw [← sum_add_distrib]
    apply sum_le_sum; intro j _
    by_cases a:i=0 <;> by_cases b:j=0 <;> simp [a,b,u]
    positivity
  have et (p : α→α→ℝ) :
      ∑ i:Punc α,∑ j:α,(p i.val j-ctr p)^2 =
            M*N*av (fun i:Punc α=>av fun j:α=> (p i.val j-ctr p)^2) := by
    have hv (q : Punc α → α → ℝ) :
        ∑ i,∑ j,q i j=M*N*av (fun i=>av (q i)) := by
      simp_rw [← av_card, av_cmul]
      dsimp only [M,N] <;> ring
    exact hv _
  have hu : L ≤ M*N*(5*rows f+4*rows (switch f)) := by
    dsimp only [L,u,z]
    rw [et]; exact mul_le_mul_of_nonneg_left (rows_ctrl f) (by dsimp only [M,N] <;> positivity)
  have hv : R ≤ M*N*(5*rows (switch f)+4*rows f) := by
    dsimp only [R,u]; rw [← hz]
    change ∑ i:Punc α,∑ j:α, (switch f i.val j-ctr (switch f))^2 ≤ _
    rw [et]
    exact mul_le_mul_of_nonneg_left (rows_ctrl (switch f)) (by dsimp only [M,N] <;> positivity)
  linarith

end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Finset
open Square

namespace Affine

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma face_face (b) (x : V n) : face b (face b x)=x := by cases b <;> simp [face]

omit [NeZero n] in
lemma orient (aff b c) (x : T n) (y) :
    act aff (b,c) (face b (x,y))=face b (lead c aff y x,y) := by
  simp only [act,Equiv.trans_apply,face_face]; rfl

omit [NeZero n] in
lemma locked (b i) : Fperm (n:=n) (b,tran i) = Equiv.refl _ := by
  apply Equiv.ext; intro ⟨⟨j,k⟩,hx⟩; apply Subtype.ext
  cases b <;> simp [Fperm,act,face,leadPerm,lead]

section Torus

variable {α : Type} [Fintype α] [Nonempty α] (f : α × V n → ℝ)
    (p : Family Gen α)

omit [Nonempty α] in
lemma chart_cost (b : Bool) (hn : ∀ i : Bool,p (b,tran i)=Equiv.refl _) :
    chart f b ≤ gap0 * ∑ c:Cmd, stepE f p (b,c) := by
  let F y i x := f (i,face b (x,y))
  let H (c:Cmd) (y x : T n) (i:α) :=
      (F y (p (b,c) i) (lead c true y x)-F y i x)^2
  let Z c (y : T n) := av fun i:α=> av fun x:T n=> H c y x i
  have he (y : T n) :
      av (fun i=>var2 (F y i)) ≤ gap0*∑ c:Cmd,Z c y := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    have ho := square_gap (F y) (fun s=> p (b,sh s))
    have hj : (∑ s:Shears, meanSq (changeF (F y) s (p (b, sh s)))) =
           ∑ s:Shears,Z (sh s) y := rfl
    have hk : (∑ s:Bool, meanSq (shifted (F y) s))=∑ s:Bool,Z (tran s) y := by
      apply sum_congr rfl; intro i _
      simp only [Z,H,hn,tran,lead,ite_true, if_true]
      rfl
    rw [hj,hk] at ho
    refine ho.trans (mul_le_mul_of_nonneg_left ?_ (by linarith [gapFuel_pos]))
    refine le_add_of_nonneg_right (sum_nonneg ?_)
    intro i _
    exact av_nonneg _ fun i=> av_nonneg _ (fun _=> sq_nonneg _)
  have ht (c:Cmd) : stepE f p (b,c) = av (Z c) := by
    unfold stepE energy; rw [av_prod]
    unfold Z
    rw [av_swap (f:=fun y i=>av fun x=>H c y x i)]
    congr 1
    funext i
    let L (r : V n) := (f (((p (b,c)).prodCongr (act true (b,c))) (i,r)) - f (i,r))^2
    change av L= _
    rw [← av_perm (face b) L,av_prod,av_swap (fun (x y:T n)=>L (face b (x,y)))]
    congr 1
    funext y
    congr 1
    funext x
    unfold L; simp only [Equiv.prodCongr_apply,Prod.map_apply,orient]; rfl
  unfold chart
  rw [av_swap (fun i (y:T n) =>var2 (F y i))]
  simp_rw [ht,← av_sum]
  rw [← av_cmul]
  exact av_mono he

omit [Nonempty α] in
lemma torus (hp : ∀ b i : Bool,p (b,tran i)=Equiv.refl _) :
    av (fun i : α=>var2 (fun j:V n=>f (i,j))) ≤
       gap0* ∑ j:Gen, stepE f p j := by
  have hk (i:α) : var2 (fun j:V n=>f (i,j)) ≤
          av (fun y:T n=>var2 (fun x=> f (i,face true (x,y)))) +
          av (fun y:T n=>var2 (fun x=> f (i,face false (x,y)))) := by
    rw [var2_prod]
    apply add_le_add
    · simp only [face,ite_true, if_true,Equiv.prodComm_apply]; exact le_rfl
    · simpa only [face,Bool.false_eq_true,ite_false, if_false,Equiv.refl_apply] using
         var2_project (fun (x y:T n)=>f (i,(x,y)))
  have he := av_mono (g:=fun i=>
          av (fun y:T n=>var2 (fun x=> f (i,face true (x,y)))) +
          av (fun y:T n=>var2 (fun x=> f (i,face false (x,y)))))
           (f:=fun i:α=>var2 (fun j:V n=>f (i,j))) hk
  rw [av_add] at he
  rw [Fintype.sum_prod_type,Fintype.sum_bool,mul_add]
  refine le_trans he (add_le_add ?_ ?_)
  · exact chart_cost f p _ (hp true)
  · exact chart_cost f p _ (hp false)

end Torus
end Affine
end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis.Affine
noncomputable section
open Square Finset

variable {n : ℕ} [Fact n.Prime]

instance frame_NE : Nonempty (Frame n) := nonempty_punc

lemma slice_frame {y : T n} (hy : y≠0)
    (f : T n → ℝ) :
    var2 f ≤ gap0*∑ c : Cmd, energy 2 f (lead c false y) := by
  let j : Bool := decide (y.1≠0)
  let v := if j then y.1 else y.2
  have hv : v≠0 := by
    simp only [v]; split
    · next h=> simpa only [j,decide_eq_true_eq] using h
    · next h=>
      have eh : y.1=0 := by simpa [j] using h
      exact fun e=>hy (Prod.ext eh e)
  let p := zoom v hv
  have he (c:Shears) (x : T n) :
      p (shear c.1 (-(amount c.2:ZMod n)) x) = lead (sh c) false y (p x) := by
    rcases c with ⟨a,b⟩; cases a <;> simp [p,zoom,shear,lead,shPerm] <;> ring
  have ht (i) (x : T n) :
      p (x+axial i) = lead (ov i j) false y (p x) := by
    cases i <;> simp [p,zoom,lead,crossTerm,axial,v,mul_add] <;> split <;> simp_all
  let F := fun (_ : Unit) x=> f (p x)
  let u := fun (_ : Shears) => Equiv.refl Unit
  have H := square_gap F u
  have hz : av (fun i=>var2 (F i))=var2 f := by
    simp only [F,av_const,var2_sum,av_perm p f,
       av_perm p (fun i=> f i^2)]
  have ek (c) : meanSq (changeF F c (u c))=energy 2 f (lead (sh c) false y) := by
    simp only [meanSq,changeF,F,av_const,he]
    exact av_perm p (fun x=> (f (lead (sh c) false y x)-f x)^2)
  have ej (i) : meanSq (shifted F i)=energy 2 f (lead (ov i j) false y) := by
    simp only [meanSq, shifted,F,av_const,ht]
    exact av_perm p (fun x=> (f (lead (ov i j) false y x)-f x)^2)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [hz,ek,ej] at H
  have hh (c : Cmd) : 0 ≤ energy 2 f (lead c false y) :=
     av_nonneg _ (fun _=>sq_nonneg _)
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (show 0≤gap0 by linarith [gapFuel_pos]))
  have hd :
     ∑ i : Bool, energy 2 f (lead (ov i j) false y) ≤
       ∑ i : Bool × Bool, energy 2 f (lead (Sum.inr i) false y) := by
    rw [Fintype.sum_prod_type]
    apply sum_le_sum; intro i _
    apply single_le_sum (fun j _=>hh (ov i j)) (mem_univ j)
  exact add_le_add (le_add_of_nonneg_right (sum_nonneg fun i _=> hh (tran i))) hd

variable (F : Frame n → ℝ) (f : V n → ℝ)

lemma fE_le (hf : ∀ i : Frame n,f i.val=F i) (b : Bool) (c) :
    weighingU n * av (fun i : Punc (T n)=> fSliceE f b c i.val) ≤
      weighingF n*energy 2 F (Fperm (b,c)) := by
  let g := fun i:V n => (f (act false (b,c) i)-f i)^2
  have he (i : Frame n) : (F (Fperm (b,c) i)-F i)^2 = g i.val := by
    rw [← hf,← hf]; rfl
  have hs (x : V n) :
      (∑ i:Frame n,g i.val)=∑ i:V n,g i := by
    rw [punc_sum]
    apply sum_congr rfl; intro i _; split
    · next h=> subst i; simp [g,nodrift]
    · rfl
  unfold energy weighingF
  rw [av_card]
  simp only [he]
  rw [hs 0,← Fintype.sum_equiv (face b) (fun i=>g (face b i)) g (fun _=>rfl),
     Fintype.sum_prod_type, sum_comm]
  have hc (y : T n) :
      (order n:ℝ)* fSliceE f b c y = ∑ x:T n,g (face b (x,y)) := by
    unfold fSliceE energy fSlice
    rw [av_card]; simp only [g,orient]
  unfold weighingU
  rw [mul_assoc,← av_cmul,av_card]
  simp only [hc]
  rw [punc_sum (fun y : T n=> ∑ x:T n,g (face b (x,y)))]
  exact sum_le_sum fun i _=> by split; apply sum_nonneg fun _ _=>sq_nonneg _; exact le_rfl

lemma slice_E (b : Bool) (hf : ∀ i : Frame n,f i.val=F i) :
    weighingU n * rows (fSlice f b) ≤
       gap0 * weighingF n * ∑ c:Cmd, energy 2 F (Fperm (b,c)) := by
  have he : rows (fSlice f b) ≤ gap0 * ∑ c:Cmd,av (fun i : Punc (T n)=> fSliceE f b c i.val) := by
    rw [← av_sum,← av_cmul]
    exact av_mono fun i=> slice_frame i.prop (fSlice f b i.val)
  have hs := sum_le_sum (s:=(univ : Finset Cmd)) fun c _ => fE_le F f hf b c
  rw [← mul_sum,← mul_sum] at hs
  have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ weighingU n by unfold weighingU; positivity)
  have hu := mul_le_mul_of_nonneg_left hs (show 0≤gap0 by linarith [gapFuel_pos])
  linarith

lemma frame_gap :
    var2 F ≤ (9*gap0)*energies Fperm F := by
  let f (i : V n) := if h : i≠0 then F ⟨i,h⟩ else 0
  have hf (i : Frame n) : f i.val=F i := by simp [f,i.prop]
  have ek := punctured (fun (i j : T n)=>f (i,j))
  have he := slice_E F f true hf
  have hg := slice_E F f false hf
  change weighingF n * var2 (fun i : Frame n=> f (i.val.1,i.val.2)) ≤
          weighingU n * (9*(rows _+rows _)) at ek
  have h0 : (fun i : Frame n=> f (i.val.1,i.val.2))=F := funext hf
  have h1 : fSlice f true = fun i j=> f (i,j) := by ext; rfl
  have h2 : fSlice f false = fun i j=> f (j,i) := by ext; rfl
  rw [h0] at ek
  change weighingF n*var2 F≤ weighingU n * (9*(rows (fun i j=>f (i,j))
                                    +rows (fun i j=>f (j,i)))) at ek
  rw [← h1,← h2] at ek
  unfold energies
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  apply le_of_mul_le_mul_left (a:=weighingF n)
  · linarith
  · exact Nat.cast_pos.mpr Fintype.card_pos

variable (l : ℕ) [NeZero l]

/-- Uniform spectral input needed by the conditional averaging. -/
theorem slice_gap : expands (gens (n:=n) l) (10*gap0) := by
   intro f
   rw [var2_prod]
   have h1 := torus f Fperm locked
   have hx : gap0 * ∑ j:Gen,stepE f Fperm j=gap0*energies (gens l) f := rfl
   rw [hx] at h1
   let g i := av fun j=> f (i,j)
   have h2:=frame_gap g
   have hu : energies Fperm g ≤ energies (gens l) f :=
      sum_le_sum fun j _ => energy_project f _ _
   have he := mul_le_mul_of_nonneg_left hu (show 0≤9*gap0 by linarith [gapFuel_pos])
   change _ + var2 g ≤ _
   linarith

theorem bits_gap : expands (α:=V l) (act true) gap0 := by
  intro f
  have h := torus (fun x : Unit × V l=> f x.2) (fun _=>Equiv.refl Unit) (fun _ _=>rfl)
  simp only [av_const] at h
  unfold stepE energy at h
  unfold energies energy
  simp only [Equiv.prodCongr_apply,Prod.map_snd,av_prod,av_const] at h ⊢
  exact h

end
end ExactDerandomization.Analysis.Affine

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Square _root_.OAI.ExactDerandomization.Analysis.Affine Finset

lemma pct_pos {n} (h : 0<n) (k) : 0<pct n k := by unfold pct; unfold side; positivity

lemma side_zero {n : ℕ} (h : 0<n) : side n 0=n := by simp [side]; omega
lemma side_antitone (n : ℕ) : Antitone (side n) := by
  intro a b e
  exact Nat.add_le_add_right (Nat.div_le_div_left
       (Nat.pow_le_pow_right (by omega) e) (pow_pos (by omega) _)) 1
lemma side_le {n} (h : 0<n) (k : ℕ) : side n k≤n :=
  le_trans (side_antitone n (Nat.zero_le k)) (le_of_eq (side_zero h))

lemma rate_ratio {n k} (hp : 0<n) :
    (2^k:ℝ)⁻¹ ≤ (side n k:ℝ)/n ∧
     (2^k≤n → (side n k:ℝ)/n ≤ 2 * (2^k:ℝ)⁻¹) := by
  have h0 : 0 < 2^k := pow_pos (show 0< (2:ℕ) by omega) _
  have e := Nat.mod_lt (n-1) h0
  have h : n-1 = (side n k-1)*2^k+(n-1)%(2^k) := by
    simp [side,Nat.div_add_mod']
  have ht : (side n k-1)*2^k+2^k=side n k*2^k := by
    rw [show (side n k -1)*2^k+2^k=(side n k-1+1)*2^k by ring]
    congr 1
  constructor
  · have hu : n≤ side n k*2^k := by omega
    have he : (n:ℝ) ≤ side n k* (2:ℝ)^k := by exact_mod_cast hu
    field_simp <;> linarith
  · intro hg
    have hu : side n k *2^k≤2*n := by omega
    have he : (side n k:ℝ)* (2:ℝ)^k≤2*n := by exact_mod_cast hu
    field_simp <;> linarith

lemma pct_bounds {n k} (h : 2^k≤n) : rate k ≤ pct n k ∧ pct n k ≤16*rate k := by
  have hn : 0<n := lt_of_lt_of_le (by positivity) h
  obtain ⟨h1,h2⟩ := rate_ratio (k:=k) hn
  refine ⟨pow_le_pow_left₀ (by positivity) h1 4,?_⟩
  have he := pow_le_pow_left₀ (by positivity) (h2 h) 4
  unfold pct rate
  calc _ ≤ _ := he
       _ = _ := by ring

variable {n : ℕ} [Fact n.Prime]

lemma wrest (k) (v : V (side n k)) :
    restr k (vwide k v : V n) ∧ vshort k (vwide k v : V n) = v := by
  have h (i : ZMod (side n k)) : (↑i.val:ZMod n).val=i.val := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt i) (side_le (NeZero.pos n) k))]
  simp only [restr, each,vwide,vshort,vmap,h,ZMod.val_lt,ZMod.natCast_zmod_val] <;> simp
lemma restw (k) (v : V n) (h : restr k v) : vwide k (vshort k v)=v := by
  unfold restr each at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  simp only [vwide,vshort,vmap,ZMod.val_natCast,Nat.mod_eq_of_lt,h1,h2,h3,h4,ZMod.natCast_zmod_val]

lemma hit_open (k) (y : ZMod n) (s : pc n k) : hit k y (openP k y s) := by
  simp only [openP,hit,vEval,sub_add_cancel]
  exact (wrest k s.2).1
lemma close_open (k) (y : ZMod n) (s : pc n k) : closeP k y (openP k y s)=s := by
  simp only [openP,closeP,vEval,sub_add_cancel,(wrest k s.2).2]
lemma open_close (k) (y : ZMod n) (s : Channel n) (h : hit k y s) :
    openP k y (closeP k y s)=s := by
  simp only [openP,closeP,restw k _ h]; simp only [vEval,add_sub_cancel_right]

lemma ratioP (n : ℕ) [Fact n.Prime] (k) :
    (Fintype.card (pc n k):ℝ)=(Fintype.card (Channel n):ℝ)*pct n k := by
  simp only [Channel,pc,pct,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  field_simp
  rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

lemma conditionP (k) (y : ZMod n) (f : Channel n → ℝ) :
    av (fun s=>if hit k y s then f s else 0) = pct n k * atP k y f := by
  classical
  have he : ∑ s : Channel n, (if hit k y s then f s else 0)=∑ s,f (openP k y s) := by
    rw [← sum_filter]
    symm
    let e : pc n k ≃ {s:Channel n//hit k y s} :=
      ⟨fun s=>⟨openP k y s,hit_open k y s⟩,fun s=>closeP k y s,
         close_open k y,fun s=>Subtype.ext (open_close k y _ s.prop)⟩
    rw [sum_subtype _ (p:=hit k y) (by simp) f]
    exact Fintype.sum_equiv e _ (fun s=> f s.val) (fun _=>rfl)
  rw [← av_card,← av_card] at he
  rw [ratioP] at he
  unfold atP
  apply mul_left_cancel₀ (show (Fintype.card (Channel n):ℝ)≠0 by positivity)
  rw [he,mul_assoc]

lemma contained (k j : ℕ) (e : j≤k) {y : ZMod n} {s} (h : hit k y s) : hit j y s := by
  have := side_antitone n e
  simp only [hit, restr, each] at *; omega

lemma allhit (y : ZMod n) (s) : hit 0 y s := by
  simp only [hit,restr,each,side_zero (NeZero.pos n),ZMod.val_lt]; tauto

lemma marginal (k) (y : ZMod n) : av (ind k y)=pct n k := by
  unfold ind
  simpa only [ind,atP,av_const,mul_one] using conditionP k y (fun _=>1)

lemma pct_le (n : ℕ) [Fact n.Prime] (k) : pct n k ≤ 1 := by
  rw [← marginal k (0:ZMod n),← av_const (α:=Channel n) 1]
  apply av_mono; intro i; dsimp [ind]; split <;> norm_num

lemma marginal_box (k) : av (ri n k)=pct n k := by
  have h := marginal k (0:ZMod n)
  rw [av_prod] at h
  unfold ri
  simpa only [ri,ind,hit,vEval,zero_smul, add_zero,av_const] using h

lemma affine_eval (u t : ZMod n) (h) (s : Channel n) (y : ZMod n) :
    vEval (affineChannel u t h s) y=vEval s (t+y*u) := by
  simp [vEval,affineChannel,scale,add_smul,mul_smul,add_assoc]

lemma average_excl (f : V n→ℝ) (w : V n) (z : ZMod n) (e:z≠0) :
    (Fintype.card (Frame n):ℝ)*av (fun t:Frame n=> f (w+z • t.val)) + f w =
        (Fintype.card (V n):ℝ)*av f := by
  have hu := av_perm (scale z e) (fun t=> f (w+t.val))
  change av (fun t : Frame n=> f (w+z • t.val))=_ at hu
  rw [hu,av_card,av_card,punc_sum (fun t:V n=>f (w+t)),← Fintype.sum_equiv (Equiv.addLeft w)
                 _ f (fun i=>rfl)]
  have he (i:V n) : (if i=0 then 0 else f (w+i))=
                             f (w+i)-(if i=0 then f w else 0) := by split <;> simp_all
  simp [he,sum_sub_distrib]

lemma pairMean {k j} {x y : ZMod n} (he : y≠x) :
    atP k x (ind j y) ≤ 2*pct n j ∧ (k=j → atP k x (ind j y) ≤ pct n j) := by
  let f (v : V (side n k)) (s : Frame n) := ind j y (openP k x (s,v))
  let value v := av (f v)
  have hk : atP k x (ind j y)=av value := by rw [atP,av_prod,av_swap]
  let M : ℝ := Fintype.card (Frame n)
  let N : ℝ := Fintype.card (V n)
  have h0 : 1 ≤ M := by
    dsimp only [M]; exact_mod_cast (show 1≤ Fintype.card (Frame n) from Fintype.card_pos)
  have hmm : M+1=N := by
    dsimp only [M,N]; exact_mod_cast card_punc (α:=V n)
  have hv (v : V (side n k)) : M*value v + ri n j (vwide k v)=N*pct n j := by
    have e := average_excl (ri n j) (vwide k v) (y-x) (sub_ne_zero.2 he)
    rw [marginal_box] at e
    have eq : f v= _ := show f v = fun s:Frame n=>ri n j (vwide k v+(y-x) • s.val) by
      ext s
      have hl : vEval (openP k x (s,v)) y=vwide k v+(y-x) • s.val := by
        simp only [vEval,openP,sub_smul]; abel
      simp only [f,ind,hit,ri,hl]
    dsimp only [value]; rw [eq]; exact e
  constructor
  · rw [hk]
    refine le_trans (av_mono (f:=value) (g:=fun _ => 2*pct n j) (fun i=>?_)) (le_of_eq (av_const _))
    have e := hv i
    have hq := pct_pos (NeZero.pos n) j
    have hr : 0 ≤ ri n j (vwide k i) := by unfold ri; split <;> norm_num
    nlinarith
  intro e; subst k
  rw [hk]
  refine le_trans (av_mono (f:=value) (g:=fun _ => pct n j) (fun i=>?_)) (le_of_eq (av_const _))
  have he := hv i
  rw [ri,ite_eq_left (wrest j i).1] at he
  have ht := pct_le n j
  nlinarith

lemma pair_avg (k j) (x y : ZMod n) :
    av (fun i=> ind k x i * ind j y i) = pct n k * atP k x (ind j y) := by
  rw [← conditionP]
  apply congrArg av
  funext i
  unfold ind; split <;> simp_all

lemma ind_mul (k) (x : ZMod n) (i) : ind k x i*ind k x i=ind k x i := by unfold ind; split <;> norm_num

/-- Variance estimate for deterministic test set. -/
lemma count_var {α : Type} (s : Finset α) (g : α → ZMod n)
    (h : Set.InjOn g s) (k : ℕ) :
    let f i := ∑ j ∈ s, ind k (g j) i
    av f = s.card*pct n k ∧ var2 f ≤ s.card*pct n k := by
  let p:=pct n k
  let f (i) := ∑ j∈s, ind k (g j) i
  have he : av f=s.card*p := by simp only [f,av_sum,marginal,sum_const,nsmul_eq_mul,p]
  refine ⟨he,?_⟩
  rw [var2_sum]
  change av (fun i=> (f i)^2)-_≤_
  classical
  have hi (a) (ha : a∈s) (b) (hb : b∈s) :
      av (fun i=>ind k (g a) i*ind k (g b) i) ≤
           p*p+(if a=b then p else 0) := by
    by_cases hx:a=b
    · subst a; rw [ite_eq_left rfl]; simp only [ind_mul,marginal]; dsimp [p] <;> nlinarith
    · rw [ite_eq_right hx,add_zero,pair_avg]
      have eq := pairMean (k:=k) (j:=k) (x:=g a) (y:=g b) (fun w=>hx (h ha hb w.symm))
      exact mul_le_mul_of_nonneg_left (eq.2 rfl) (le_of_lt (pct_pos (NeZero.pos n) k))
  have hj : av (fun i=>(f i)^2) =
       ∑ a∈s,∑ b∈s, av (fun i=>ind k (g a) i*ind k (g b) i) := by
    have h (i) : f i^2 = ∑ a∈s,∑ b∈s,ind k (g a) i*ind k (g b) i := by
      simp_rw [←mul_sum,←sum_mul]; rw [sq]
    simp only [h,av_sum]
  have hu := sum_le_sum (s:=s) fun a ha => sum_le_sum (s:=s) (fun b hb=> hi a ha b hb)
  have hr (a) (ha : a∈s) :
      ∑ b∈s,(p*p+(if a=b then p else 0)) = s.card*(p*p)+p := by simp [sum_add_distrib,ha]
  rw [hj]
  rw [sum_congr rfl hr, sum_const,nsmul_eq_mul] at hu
  change _-(av f)^2 ≤ (s.card:ℝ)*p
  rw [he]; linarith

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

section

namespace ExactDerandomization.Analysis
noncomputable section
open Finset

namespace Meter
variable {α β : Type}

variable (u : Meter α)

lemma I0 : u.I (fun _=>0)=0 := by simpa using u.scl 0 (fun _=>0)
lemma positive {f} (h : ∀ i,0≤f i) : 0≤u.I f :=
   le_trans (le_of_eq u.I0.symm) (u.mono h)
lemma Ineg (f) : u.I (fun i=> -f i) = -u.I f := by simpa using u.scl (-1) f
lemma Isub (f g): u.I (fun i=>f i-g i)=u.I f-u.I g := by
  simp only [sub_eq_add_neg,u.add,u.Ineg]
lemma m2nn (f) : 0≤ u.m2 f := u.positive fun _=>sq_nonneg _
lemma m4nn (f) : 0≤ u.m4 f := u.positive fun _=> by positivity
lemma Lnn (f) : 0≤u.L f := fourth_nn _
lemma L4 (f) : u.L f^4=u.m4 f := fourth_four (u.m4nn _)

lemma LP {f : α → ℝ} {c : ℝ} (hc : 0≤ c) : u.L f ≤ c ↔ u.m4 f ≤ c^4 := by
  constructor
  · intro h; rw [← L4]; exact pow_le_pow_left₀ (u.Lnn _) h _
  · intro h
    exact (fourth_mono h).trans_eq (four_fourth hc)

lemma abs4 (z : ℝ) : |z|^4=z^4 := by rcases le_total 0 z with h|h; rw [abs_of_nonneg h]; rw [abs_of_nonpos h]; ring
lemma neg4 (z : ℝ) : (-z)^4=z^4 := by ring
lemma Labs (f) : u.L (fun i=>|f i|) = u.L f := by simp [L,m4,abs4]
lemma Lzero : u.L (fun _=>0)=0 := by simp [L,m4,u.I0,fourth]
lemma Lneg (f) : u.L (fun i=> -f i)=u.L f := by simp [L,m4,neg4]
lemma Lmul (f) (c : ℝ) : u.L (fun i=>c*f i)=|c| * u.L f := by
  unfold L m4
  simp only [mul_pow,u.scl,fourth_mul (show 0 ≤ c^4 by positivity)]
  have he := four_fourth (x:=|c|) (abs_nonneg _)
  rw [abs4] at he
  rw [he]

lemma cs (f g : α → ℝ) : (u.I fun i=> f i*g i)^2 ≤ u.m2 f*u.m2 g := by
  let x:=u.I fun i=> f i*g i
  have ht (p q:ℝ) : 0 ≤ p^2*u.m2 f-2*p*q*x+q^2*u.m2 g := by
    let F i:=p*f i-q*g i
    have he (i) : (F i)^2=p^2*f i^2-2*p*q*(f i*g i)+q^2*g i^2 := by unfold F; ring
    have hq:= u.m2nn F
    rw [m2] at hq
    simp only [he,u.add,u.Isub,u.scl] at hq
    exact hq
  have hh:=u.m2nn g
  rcases hh.eq_or_lt with hh|hh
  · by_contra h
    have he:x≠0:=by
      intro e; apply h; change x^2≤_;rw [e,← hh]; norm_num
    have hu:=ht 1 ((u.m2 f +1)/x)
    rw [←hh] at hu
    have hl : (u.m2 f+1)/x*x=u.m2 f+1:= by field_simp
    nlinarith [u.m2nn f]
  · have hu:= ht (u.m2 g) x
    change x^2≤_
    by_contra! hs
    nlinarith [mul_lt_mul_of_pos_right hs hh]

lemma m2m4 (f) : u.m2 (fun i=>f i^2)=u.m4 f := by
  unfold m2 m4
  simp only [← pow_mul]

lemma Holder2 (f g : α → ℝ) :
    u.I (fun i=> f i^2*g i^2) ≤ u.L f^2*u.L g^2 := by
  have he := u.cs (fun i=>f i^2) (fun i=>g i^2)
  rw [m2m4,m2m4,←L4,← L4] at he
  set x := u.I _
  have hd : 0≤ u.L f^2*u.L g^2 := by positivity
  nlinarith

lemma Holder3 (f g : α → ℝ) :
    u.I (fun i=> f i*g i^3) ≤ u.L f * u.L g^3 := by
  have he := u.cs (fun i=>f i*g i) (fun i=>g i^2)
  have hs := u.Holder2 f g
  rw [m2m4,←L4,m2] at he
  simp only [mul_pow] at he
  have hk (i : α) : f i*g i*g i^2=f i*g i^3 := by ring
  simp_rw [hk] at he
  have hz : 0≤u.L f *u.L g^3 := by have := u.Lnn f; have := u.Lnn g; positivity
  nlinarith [mul_le_mul_of_nonneg_right hs (show 0≤ u.L g^4 by positivity)]

lemma mink (f g : α → ℝ) : u.L (fun i=> f i+g i)≤ u.L f+u.L g := by
  let z:=fun i=> f i+g i
  have he:u.L z ^4=u.I (fun i=> f i*z i^3)+u.I (fun i=>g i*z i^3) := by
    rw [← Meter.add,u.L4]; unfold m4
    congr 1; ext i; unfold z; ring
  have hu:=u.Lnn z
  change u.L z≤_
  by_contra! hv
  have hh : 0< u.L z := by linarith [u.Lnn f,u.Lnn g]
  have hx := u.Holder3 f z; have hy := u.Holder3 g z
  nlinarith [mul_lt_mul_of_pos_right hv (pow_pos hh 3)]

end Meter
end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Square _root_.OAI.ExactDerandomization.Analysis.Affine

/- formula over any ring -/
namespace Wrap
variable {R : Type} [CommRing R]

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
lemma act_formula (aff : Bool) (g : Gen) (x : V m) : act aff g x=pol aff g x := by
  have hl (x y : T m) (c) : lead c aff y x=lower aff c x y := by
    cases c with
    | inl b =>
      cases b with
      | inl b => rcases b with ⟨c,d⟩; cases c <;> rfl
      | inr b => cases aff <;> cases b <;> simp [lead,lower,axial,Prod.ext_iff]
    | inr b => rcases b with ⟨c,d⟩; cases c <;> cases d <;> simp [lead,lower,crossTerm,Prod.ext_iff]
  cases g with
  | mk b c=> cases b <;> simp [face,act,pol,leadPerm,hl]

omit [NeZero m] in
lemma reduce_add (x y) : reduceV m (x+y)=reduceV m x+reduceV m y := by
  simp [reduceV,vmap]

omit [NeZero m] in
lemma reducePol (g) (x) : reduceV m (pol true g x)=pol true g (reduceV m x) := by
  let p (v : ℤ × ℤ) := ((v.1: ZMod m),(v.2:ZMod m))
  have he (c) (x y : ℤ × ℤ) : p (lower true c x y) = lower true c (p x) (p y) := by
    cases c with
    | inl b => cases b with
      | inl b=> rcases b with ⟨i,j⟩; cases i <;> simp [lower,p]
      | inr b=> cases b <;> simp [lower,p]
    | inr b=> rcases b with ⟨i,j⟩; cases i <;> cases j <;> simp [lower,p]
  change (p _, p _) = pol true _ (p _,p _)
  cases g with
  | mk b c=> cases b <;> simp [pol,he]

lemma reraise (x : V m) : reduceV m (raiseV x)=x := by
  simp [reduceV,vmap,raiseV]

lemma modulo (z : Four ℤ) :
    raiseV (reduceV m z)=vmap (fun i=>i%(m:ℤ)) z := by
  simp only [reduceV,raiseV,vmap,ZMod.val_intCast]

omit [NeZero m] in
lemma affine_apply (g) (x y : V m) (b : ZMod m) :
    act true g (x-b • y)=act true g x-b • act false g y := by
  simp only [act_formula]
  have he c (x y z v : T m) :
      lower true c (x-b • z) (y-b • v) = lower true c x y - b • lower false c z v := by
    cases c with
    | inl a =>
      cases a with
      | inl a=> rcases a with ⟨i,j⟩; cases i <;> ext <;> simp [lower] <;> ring
      | inr a=> cases a <;> ext <;> simp [lower] <;> ring
    | inr a=> rcases a with ⟨i,j⟩; cases i <;> cases j <;> ext <;> simp [lower] <;> ring
  cases g with
  | mk b c=> cases b <;> simp [pol,he]

lemma rem_one (x : ℤ) (h : -(4*(m:ℤ)) ≤ x ∧ x < 4*(m:ℤ)) :
    x+(m:ℤ)*((↑(chooseOne m x).val:ℤ)-5)=x%(m:ℤ) := by
  have hm : 0<(m:ℤ) := by exact_mod_cast NeZero.pos m
  have h1 : -4 ≤ x/(m:ℤ) := (Int.le_ediv_iff_mul_le hm).2 (by linarith [h.1])
  have h2 := Int.ediv_lt_of_lt_mul hm h.2
  have he : (↑(chooseOne m x).val : ℤ)-5=-(x/(m:ℤ)) := by dsimp [chooseOne]; omega
  rw [he]
  have h := Int.emod_add_mul_ediv x (m:ℤ)
  linarith

lemma pol_bounded (x : V m) (g) :
    each (fun i : ℤ=> -(4*(m:ℤ)) ≤ i ∧ i < 4*(m:ℤ)) (pol true g (raiseV x)) := by
  let ith (p : T m) := ((p.1.val:ℤ),(p.2.val:ℤ))
  let f i := -(4*(m:ℤ)) ≤ i ∧ i < 4*(m:ℤ)
  have h1 (p : ZMod m) : 0 ≤ (p.val:ℤ) ∧ (p.val:ℤ) < m := by
    constructor; positivity; exact_mod_cast ZMod.val_lt p
  have hp (p : ZMod m) : f p.val := by have h:=h1 p; dsimp [f]; omega
  have he (c) (p q : T m) :
      f (lower true c (ith p) (ith q)).1 ∧ f (lower true c (ith p) (ith q)).2 := by
    have h := h1 p.1; have h' := h1 p.2; have e:=h1 q.1; have e' := h1 q.2
    cases c with
    | inl b => cases b with
      | inl b=> rcases b with ⟨i,j⟩; cases i <;> cases j <;> dsimp [ith,f,lower,amount] <;> omega
      | inr b=> cases b <;> dsimp [ith,f,lower] <;> omega
    | inr b=> rcases b with ⟨i,j⟩; cases i <;> cases j <;> dsimp [ith,f,lower] <;> omega
  cases g with
  | mk b c =>
   cases b
   · exact ⟨(he c x.1 x.2).1,(he c x.1 x.2).2,hp _,hp _⟩
   · exact ⟨hp _,hp _,he c x.2 x.1⟩

variable {n : ℕ} [Fact n.Prime]

lemma affine_box (k : ℕ) (g) (s : pc n k) :
    act true g (vwide k s.2:V n)+reduceV n (addin (side n k) (guessP k g s))
       = vwide k (act true g s.2) := by
  let z := pol true g (raiseV s.2)
  let l := side n k
  have hv (x:V l) : vwide k x=reduceV n (raiseV x) := by
    simp only [reduceV,vwide,raiseV,vmap,Int.cast_natCast]
  have he : act true g s.2=reduceV l z := by rw [act_formula]; dsimp [z,l]; rw [reducePol,reraise]
  rw [hv,hv,act_formula,← reducePol, ← reduce_add,he, modulo]
  apply congrArg (reduceV n)
  obtain ⟨e,h,i,t⟩ := pol_bounded s.2 g
  exact Prod.ext (Prod.ext (rem_one _ e) (rem_one _ h)) (Prod.ext (rem_one _ i) (rem_one _ t))

lemma variant_pin (k) (g) (y : ZMod n) (s : pc n k) :
    Variant k g (guessP k g s) (openP k y s)=openP k y (gens (side n k) g s) := by
  refine Prod.ext ?_ ?_
  · rfl
  · change act true g (vwide k s.2-y • s.1.val) + _ = vwide k _ - y • act false g s.1.val
    rw [affine_apply]
    change _ = vwide k (act true g s.2)-_
    rw [← affine_box k g s]; abel

end Wrap
end
end ExactDerandomization.Analysis

end

section

set_option synthInstance.maxSize 1024

namespace ExactDerandomization.Analysis
noncomputable section
open Finset Square _root_.OAI.ExactDerandomization.Analysis.Affine

namespace Env

variable {n w d : ℕ} [Fact n.Prime]
theorem hits (k j) (x y : ZMod n) (s : Slice n k j w) :
    mask k j x y (outward k j x y s) := ⟨hit_open ..,hit_open ..⟩

theorem two_cond (k j : ℕ) (x y : ZMod n) (f : Env n w → ℝ) :
    av (fun s=> if mask k j x y s then f s else 0) =
        pct n k * pct n j * cond k j x y f := by
  let h (v w : Channel n) := av fun t : Channel n × Salt _ => f (v,w,t)
  have he (v : Channel n) :
      av (fun a : Channel n × Channel n × Salt w =>
        if mask k j x y (v,a) then f (v,a) else 0)
       = if hit k x v then pct n j*atP j y (h v) else 0 := by
    cases em : decide (hit k x v)
    · have h : ¬hit k x v := decide_eq_false_iff_not.mp em
      simp [mask,h,av_zero]
    have hx : hit k x v := of_decide_eq_true em
    simp only [mask, hx,true_and,ite_true, if_true]
    rw [av_prod,← conditionP j y (h v)]
    congr 1
    ext i
    by_cases e : hit j y i
    · simp [e,h]
    · simp [e,av_zero]
  rw [av_prod]
  change av (fun a=> av (fun b=> if mask k j x y (a,b) then f (a,b) else 0)) = _
  simp_rw [he]
  rw [conditionP]
  unfold atP cond
  rw [av_cmul, mul_assoc,av_prod]
  unfold outward h
  simp only [av_prod]

end Env
end
end ExactDerandomization.Analysis

end

section

set_option synthInstance.maxSize 2048
namespace ExactDerandomization.Analysis
noncomputable section
open Square _root_.OAI.ExactDerandomization.Analysis.Affine Finset

lemma expands_product {α β γ δ : Type}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [Fintype γ] [Fintype δ]
    {f : Family γ α} {g : Family δ β} {C : ℝ}
    (hf : expands f C) (hg : expands g C) (hC : 0≤C) :
    expands (unionG f g) C := by
  intro w
  rw [var2_prod,energies,Fintype.sum_sum_type,mul_add,add_comm]
  apply add_le_add
  · refine le_trans (hf _) (mul_le_mul_of_nonneg_left ?_ hC)
    unfold energies
    exact sum_le_sum fun i _=> energy_project w (f i) (Equiv.refl β)
  · let v (i : α) (j) := w (i,j)
    have he := av_mono (f:=fun i=>var2 (v i)) (g:=fun i=>C*energies g (v i)) (fun i=>hg _)
    simp only [energies,av_cmul,av_sum] at he
    refine he.trans (le_of_eq ?_)
    congr 1
    apply sum_congr rfl
    intro i _
    unfold energy
    rw [av_prod]
    rfl

lemma nonneg_en {α γ : Type} [Fintype α] [Fintype γ] (g : Family γ α) (f) :
    0 ≤ energies g f :=
  sum_nonneg fun _ _=>av_nonneg _ fun _=>sq_nonneg _

namespace Env
variable {n w d : ℕ} [Fact n.Prime]

lemma full_gap (k j : ℕ) :
    expands (mixP k j : Family Choice (Slice n k j d)) (10*gap0) := by
  have hh : 0≤gap0 := by linarith [gapFuel_pos]
  refine expands_product (slice_gap _) (expands_product (slice_gap _)
       (expands_product (slice_gap _) ?_ (by positivity)) (by positivity)) (by positivity)
  intro f
  have H := bits_gap (2^d) f
  have hg : 0≤energies (act true) f := nonneg_en _ _
  exact le_trans H (mul_le_mul_of_nonneg_right (by linarith) hg)

theorem winner_roll (k j : ℕ) (x y : ZMod n) (e : d≤w) (z : Salt (w-d)) (s : Slice n k j d)
    (a : Atom) :
    let o := exportP k j x y e z
    rol k j e a (winner k j x y a (o s)) (o s) = o (fullact k j a s) := by
  rcases a with ⟨b, i|i|i|i⟩ <;> cases b <;>
    rcases s with ⟨s1,s2,s3,s4⟩ <;>
    simp [rol,rollG,winner,exportP,outward,unionG,subSalt,mixP,fullact,
        Wrap.variant_pin,close_open,rolling]

omit [Fact (Nat.Prime n)] in
lemma atom_mix (k j : ℕ) (f : Slice n k j d → ℝ) (s) :
    lazyK (mixP k j) f s= weight*∑ a:Atom,f (fullact k j a s) := by
   have he (f:Atom→ℝ) : weight*∑ a,f a=av f := by unfold weight av avs; simp [div_eq_mul_inv] <;> ring
   rw [he,av_prod,av_swap]
   unfold lazyK fullact
   congr 1
   funext i
   simp [av,avs]

lemma pathFold (α : Type) [Fintype α] (l) (f : Paths α (l+1)→ℝ) :
    ∑ a,f a = ∑ a:α,∑ b:Paths α l,f (a,b) := Fintype.sum_prod_type _

lemma sampler_identity (k j : ℕ) (x y : ZMod n) (e : d ≤ w) (z : Salt (w-d)) (l : ℕ)
    (f : Env n w → ℝ) (s : Slice n k j d) :
    sampling k j x y e l f (exportP k j x y e z s) =
       walk (mixP k j) (panel k j x y e z f) l s := by
  induction l generalizing s with
  | zero =>
    simp [sampling,walk,go,live,exportP,panel]
  | succ l ih =>
    let o := exportP k j x y e z
    unfold sampling
    rw [walk,atom_mix,mul_sum,pathFold]
    apply sum_congr rfl; intro a _
    simp_rw [pathFold Roller]
    rw [sum_comm]
    let b := winner k j x y a (o s)
    have he (p : Paths Atom l) (v : Paths Roller l) :
       (if live k j x y e (l:=l+1) (a,p) (b,v) (o s) then
          weight^(l+1) * f (go k j e (l:=l+1) (a,p) (b,v) (o s)) else 0) =
       weight * (if live k j x y e p v (o (fullact k j a s)) then
          weight^l*f (go k j e p v (o (fullact k j a s))) else 0) := by
      have hg : rol k j e a b (o s)=o (fullact k j a s) := winner_roll ..
      rw [live,ite_eq_left rfl,go,Equiv.trans_apply,hg]
      split; rw [pow_succ',mul_assoc]; rw [mul_zero]
    rw [Finset.sum_eq_single b]
    · rw [← ih]
      simp only [sampling, mul_sum]
      exact sum_congr rfl (fun p _ => sum_congr rfl (fun v _=> he p v))
    · intro v _ h
      have hv : v ≠ winner k j x y a (exportP k j x y e z s) := h
      simp [live,hv]
    · simp

/-- Kernel contraction for this sampling definition. Handles high salt
bits z held fixed; target here is the mean in that panel. -/
lemma sampler_est (k j : ℕ) (x y : ZMod n) (e : d≤w) (z : Salt (w-d)) (l : ℕ)
    (f : Env n w → ℝ) :
    let o := exportP k j x y e z
    let g := panel k j x y e z f
    mass4 (fun s=>sampling k j x y e l f (o s) - av g) ≤
        (1-loss Choice (10*gap0))^l * (16*mass4 g) := by
  simp only [sampler_identity]
  exact walk_mix (by linarith [gapFuel_pos]) (full_gap k j) _ _

end Env
end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis
noncomputable section
variable {α : Type}

lemma four_distance {x y C : ℝ} (h:0≤x) (e:0≤y) (hx:x≤C) (hy:y≤C) :
    |x^4-y^4|≤4*C^3* |x-y| := by
  rw [show x^4-y^4=(x-y)*(x^3+x^2*y+x*y^2+y^3) by ring,abs_mul,
     abs_of_nonneg (show 0≤x^3+x^2*y+x*y^2+y^3 by positivity)]
  have hh : x^3+x^2*y+x*y^2+y^3≤4*C^3 := by
    calc _ ≤ C^3+C^2*C+C*C^2+C^3 := by gcongr; linarith
         _ = _ := by ring
  nlinarith [mul_le_mul_of_nonneg_left hh (abs_nonneg (x-y))]
lemma ordinary {s t u : ℝ} (h : 0 ≤ s) (e : 0≤t) (hs:fourth s ≤ u) (ht:fourth t ≤ u) :
    |s-t| ≤ 4*u^3 * |fourth s-fourth t| := by
  convert four_distance (fourth_nn s) (fourth_nn t) hs ht using 2 <;> first | (with_reducible_and_instances rfl) | (rw [fourth_four h,fourth_four e])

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

namespace Machine

variable {q w h : ℕ} {M : Machine q w h}

theorem step_eq_self_of_output {x : Word} {c : Configuration q w h x.length}
    {decision : Bool} (hout : M.output c.state = some decision) (coin : Bool) :
    M.step x coin c = c := by
  simp [step, hout]

theorem run_add_of_output {x : Word} {coins : CoinTape} {t : ℕ} {b : Bool}
    (hout : M.output (M.run x coins t).state = some b) (d : ℕ) :
    M.run x coins (t + d) = M.run x coins t := by
  induction d with
  | zero => simp only [Nat.add_zero]
  | succ d ih =>
    rw [Nat.add_succ, run_succ, ih]
    exact step_eq_self_of_output hout _

theorem run_later_of_output {x : Word} {coins : CoinTape} {t u : ℕ} {b : Bool}
    (hout : M.output (M.run x coins t).state = some b) (htu : t ≤ u) :
    M.run x coins u = M.run x coins t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htu
  exact run_add_of_output hout d

theorem halted_outputs_eq {x : Word} {coins : CoinTape} {t u : ℕ} {b b' : Bool}
    (ht : M.output (M.run x coins t).state = some b)
    (hu : M.output (M.run x coins u).state = some b') : b = b' := by
  rcases le_total t u with htu | hut
  · rw [run_later_of_output ht htu] at hu
    exact Option.some.inj (ht.symm.trans hu)
  · rw [run_later_of_output hu hut] at ht
    exact Option.some.inj (ht.symm.trans hu)

theorem HaltsBy.mono {x : Word} {t u : ℕ} (ht : M.HaltsBy x t) (htu : t ≤ u) :
    M.HaltsBy x u := by
  intro coins
  obtain ⟨b, hb⟩ := ht coins
  exact ⟨b, by rw [run_later_of_output hb htu]; exact hb⟩

theorem step_eq_of_deterministic (hdet : M.Deterministic) (x : Word)
    (c : Configuration q w h x.length) (b₁ b₂ : Bool) :
    M.step x b₁ c = M.step x b₂ c := by
  unfold Deterministic at hdet
  cases b₁ <;> cases b₂ <;> simp only [step, hdet]

theorem run_eq_of_deterministic (hdet : M.Deterministic) (x : Word)
    (coins₁ coins₂ : CoinTape) (t : ℕ) :
    M.run x coins₁ t = M.run x coins₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, run_succ, ih]
    exact step_eq_of_deterministic hdet x _ _ _

theorem acceptanceProbability_le_one (x : Word) (t : ℕ) :
    M.acceptanceProbability x t ≤ 1 := by
  unfold acceptanceProbability
  apply (div_le_one (by positivity : (0 : ℚ) < 2 ^ t)).2
  have hc : (Finset.univ.filter (fun bits : Fin t → Bool =>
      M.output (M.run x (extendCoins bits) t).state = some true)).card ≤ 2 ^ t := by
    simpa using Finset.card_le_card (Finset.filter_subset
      (fun bits : Fin t → Bool => M.output (M.run x (extendCoins bits) t).state = some true)
      Finset.univ)
  exact_mod_cast hc

theorem acceptanceProbability_eq_of_output {x : Word} {t : ℕ} {b : Bool}
    (hout : ∀ coins : CoinTape, M.output (M.run x coins t).state = some b) :
    M.acceptanceProbability x t = if b then 1 else 0 := by
  cases b <;> simp [acceptanceProbability, hout]

theorem Decides.output_at_halt {A : Language} (hdec : M.Decides A)
    {x : Word} {t : ℕ} (hhalt : M.HaltsBy x t) :
    ∃ b : Bool, (b = true ↔ x ∈ A) ∧
      ∀ coins : CoinTape, M.output (M.run x coins t).state = some b := by
  obtain ⟨u, b, hb, hx⟩ := hdec x
  refine ⟨b, hb, ?_⟩
  intro coins
  obtain ⟨b', hb'⟩ := hhalt coins
  have heq : b' = b := halted_outputs_eq hb' (hx coins)
  simpa [heq] using hb'

end Machine

theorem clocked_exact_decider_mem_RL_and_BPL {A : Language} {q w h : ℕ}
    {M : Machine q w h} (hspace : M.LogSpace) (hdec : M.Decides A)
    {c k : ℕ} (hc : 0 < c)
    (hhalt : ∀ x : Word, M.HaltsBy x (polynomialClock c k x.length)) :
    A ∈ RL ∧ A ∈ BPL := by
  have hy : ∀ x ∈ A,
      M.acceptanceProbability x (polynomialClock c k x.length) = 1 := by
    intro x hx
    obtain ⟨b, hb, hout⟩ := hdec.output_at_halt (hhalt x)
    have hbt : b = true := hb.mpr hx
    simpa [hbt] using Machine.acceptanceProbability_eq_of_output hout
  have hn : ∀ x ∉ A,
      M.acceptanceProbability x (polynomialClock c k x.length) = 0 := by
    intro x hx
    obtain ⟨b, hb, hout⟩ := hdec.output_at_halt (hhalt x)
    have hbf : b = false := Bool.eq_false_iff.mpr (fun hbt => hx (hb.mp hbt))
    simpa [hbf] using Machine.acceptanceProbability_eq_of_output hout
  constructor
  · refine ⟨q, w, h, M, hspace, c, k, hc, ?_⟩
    intro x
    refine ⟨hhalt x, ?_, hn x⟩
    intro hx
    rw [hy x hx]
    norm_num
  · refine ⟨q, w, h, M, hspace, c, k, hc, ?_⟩
    intro x
    refine ⟨hhalt x, ?_, ?_⟩
    · intro hx
      rw [hy x hx]
      norm_num
    · intro hx
      rw [hn x hx]
      norm_num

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

namespace Configuration

variable {q w h n s : ℕ}

theorem eq_of_encode_eq {c d : Configuration q w h n}
    (hpc : ∀ k, |c.workPos k| ≤ (s : ℤ))
    (hpd : ∀ k, |d.workPos k| ≤ (s : ℤ))
    (hwc : ∀ k z, (s : ℤ) < |z| → c.work k z = false)
    (hwd : ∀ k z, (s : ℤ) < |z| → d.work k z = false)
    (he : c.encode hpc = d.encode hpd) : c = d := by
  have hs : c.state = d.state := congrArg Prod.fst he
  have hi : c.inputPos = d.inputPos := congrArg (fun a => a.2.1) he
  have hp : c.workPos = d.workPos := by
    funext k
    have he' := congrArg (fun a : ConfigurationCode q w h n s =>
      cellPosition s (a.2.2.1 k)) he
    simpa [encode] using he'
  have hw : c.work = d.work := by
    funext k z
    by_cases hz : |z| ≤ (s : ℤ)
    · have he' := congrArg (fun a : ConfigurationCode q w h n s =>
        a.2.2.2 k (cellIndex z hz)) he
      simpa [encode] using he'
    · rw [hwc k z (lt_of_not_ge hz), hwd k z (lt_of_not_ge hz)]
  cases c
  cases d
  cases hs
  cases hi
  cases hp
  cases hw
  rfl

end Configuration

namespace Machine

variable {q w h : ℕ} {M : Machine q w h}

theorem run_add_eq_of_eq (hdet : M.Deterministic) {x : Word}
    {coins : CoinTape} {t u : ℕ} (he : M.run x coins t = M.run x coins u) (d : ℕ) :
    M.run x coins (t + d) = M.run x coins (u + d) := by
  induction d with
  | zero => simpa using he
  | succ d ih =>
    rw [Nat.add_succ, Nat.add_succ, run_succ, run_succ, ih]
    exact step_eq_of_deterministic hdet x _ _ _

theorem haltsBy_card_codes (hdet : M.Deterministic) {x : Word} {s : ℕ}
    (hspace : ∀ t, M.spaceThrough x (fun _ => false) t ≤ s)
    (hhalt : ∃ t b, M.output (M.run x (fun _ => false) t).state = some b) :
    M.HaltsBy x (Fintype.card (ConfigurationCode q w h x.length s)) := by
  have hp : ∀ t k, |(M.run x (fun _ => false) t).workPos k| ≤ (s : ℤ) := by
    intro t k
    exact (M.workPos_abs_le_space x (fun _ => false) t k).trans
      (by exact_mod_cast hspace t)
  have hw : ∀ t k z, (s : ℤ) < |z| →
      (M.run x (fun _ => false) t).work k z = false :=
    fun t k z hz => M.work_eq_false_outside hspace t k z hz
  let T := Nat.find hhalt
  obtain ⟨b, hb⟩ : ∃ b, M.output (M.run x (fun _ => false) T).state = some b :=
    Nat.find_spec hhalt
  have htmin : ∀ t b, M.output (M.run x (fun _ => false) t).state = some b → T ≤ t := by
    intro t b ht
    exact Nat.find_min' hhalt ⟨b, ht⟩
  have hinj : Function.Injective (fun i : Fin (T + 1) =>
      (M.run x (fun _ => false) i.val).encode (hp i.val)) := by
    intro i j hij
    have he : M.run x (fun _ => false) i.val = M.run x (fun _ => false) j.val :=
      Configuration.eq_of_encode_eq (hp i.val) (hp j.val) (hw i.val) (hw j.val) hij
    have hle : ∀ a c : Fin (T + 1),
        M.run x (fun _ => false) a.val = M.run x (fun _ => false) c.val → c.val ≤ a.val := by
      intro a c hac
      by_contra hca
      have hadd := M.run_add_eq_of_eq hdet hac (T - c.val)
      have hct : c.val + (T - c.val) = T := by omega
      rw [hct] at hadd
      have ht : M.output (M.run x (fun _ => false) (a.val + (T - c.val))).state = some b := by
        rw [hadd]
        exact hb
      have := htmin _ b ht
      omega
    exact Fin.ext (Nat.le_antisymm (hle j i he.symm) (hle i j he))
  have hcard : T + 1 ≤ Fintype.card (ConfigurationCode q w h x.length s) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  intro coins
  refine ⟨b, ?_⟩
  have hT : M.output (M.run x coins T).state = some b := by
    rw [M.run_eq_of_deterministic hdet x coins (fun _ => false) T]
    exact hb
  rw [M.run_later_of_output hT (by omega)]
  exact hT

end Machine

theorem card_configurationCode (q w h n s : ℕ) :
    Fintype.card (ConfigurationCode q w h n s) =
      (q + 1) * (n + 2) ^ h * (2 * s + 1) ^ w * 2 ^ ((2 * s + 1) * w) := by
  simp only [ConfigurationCode, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, pow_mul]
  ring

theorem two_pow_clog_le (n : ℕ) : 2 ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 2) := by
  have hpos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by omega) (by omega)
  have hlt := Nat.pow_pred_clog_lt_self (by omega : 1 < 2) (by omega : 1 < n + 2)
  simp only [Nat.pred_eq_sub_one] at hlt
  calc
    2 ^ Nat.clog 2 (n + 2) = 2 ^ (Nat.clog 2 (n + 2) - 1 + 1) := by
      congr 1
    _ = 2 ^ (Nat.clog 2 (n + 2) - 1) * 2 := pow_succ _ _
    _ ≤ 2 * (n + 2) := by omega

theorem card_configurationCode_log_bound (q w h c n : ℕ) :
    Fintype.card (ConfigurationCode q w h n (c * Nat.clog 2 (n + 2))) ≤
      polynomialClock ((q + 1) * (2 * c + 1) ^ w * (2 ^ (2 * c * w) * 2 ^ w))
        (h + w + 2 * c * w) n := by
  have hl : Nat.clog 2 (n + 2) ≤ n + 2 :=
    Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
  have hhead : 2 * (c * Nat.clog 2 (n + 2)) + 1 ≤ (2 * c + 1) * (n + 2) := by
    calc
      2 * (c * Nat.clog 2 (n + 2)) + 1 = (2 * c) * Nat.clog 2 (n + 2) + 1 := by ring
      _ ≤ (2 * c) * (n + 2) + (n + 2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hl) (by omega)
      _ = (2 * c + 1) * (n + 2) := by ring
  have hbits : 2 ^ ((2 * (c * Nat.clog 2 (n + 2)) + 1) * w) ≤
      (2 * (n + 2)) ^ (2 * c * w) * 2 ^ w := by
    have he : (2 * (c * Nat.clog 2 (n + 2)) + 1) * w =
        Nat.clog 2 (n + 2) * (2 * c * w) + w := by ring
    rw [he, pow_add, pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (two_pow_clog_le n) _)
  rw [card_configurationCode]
  calc
    _ ≤ (q + 1) * (n + 2) ^ h * (((2 * c + 1) * (n + 2)) ^ w) *
        ((2 * (n + 2)) ^ (2 * c * w) * 2 ^ w) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhead w)) hbits
    _ = _ := by simp only [polynomialClock, mul_pow, pow_add] <;> ring

namespace Machine

variable {q w h : ℕ} {M : Machine q w h}

theorem Deterministic.polynomial_clock (hdet : M.Deterministic)
    (hspace : M.LogSpace) {A : Language} (hdec : M.Decides A) :
    ∃ c k : ℕ, 0 < c ∧ ∀ x : Word, M.HaltsBy x (polynomialClock c k x.length) := by
  obtain ⟨c, _hc, hs⟩ := hspace
  refine ⟨(q + 1) * (2 * c + 1) ^ w * (2 ^ (2 * c * w) * 2 ^ w),
    h + w + 2 * c * w, by positivity, ?_⟩
  intro x
  obtain ⟨t, b, _hb, hout⟩ := hdec x
  have hclock := M.haltsBy_card_codes hdet (fun u => hs x (fun _ => false) u)
    ⟨t, b, hout (fun _ => false)⟩
  exact hclock.mono (card_configurationCode_log_bound q w h c x.length)

end Machine

theorem L_subset_RL : L ⊆ RL := by
  intro A hA
  obtain ⟨q, w, h, M, hdet, hspace, hdec⟩ := hA
  obtain ⟨c, k, hc, hclock⟩ := hdet.polynomial_clock hspace hdec
  exact (clocked_exact_decider_mem_RL_and_BPL hspace hdec hc hclock).1

theorem two_trial_probability_gap {p : ℚ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    3 / 4 ≤ 1 - (1 - p) ^ 2 := by
  have ht := mul_nonneg (sub_nonneg.mpr hp)
    (sub_nonneg.mpr hp1)
  nlinarith

end ExactDerandomization

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_TransitionTables
attribute [-instance] _root_.OAI.ExactDerandomization.Analysis.Env.pathFin _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Counter.cond_nz _root_.OAI.ExactDerandomization.Counter.marker_left _root_.OAI.ExactDerandomization.Counter.marker_right _root_.OAI.ExactDerandomization.Counter.scan_lt _root_.OAI.ExactDerandomization.Counter.scan_zero _root_.OAI.ExactDerandomization.Counter.tweak_other _root_.OAI.ExactDerandomization.Counter.tweak_self _root_.OAI.ExactDerandomization.Counter.tweak_stay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Finite transition tables, configuration semantics, and reindexing into finite machines.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-!
A notational convenience: transition tables whose finite index sets
are not necessarily written as Fin k. Reindex back to Machine without
changing any run.
-/

namespace ExactDerandomization.Table

variable (S W H : Type)

namespace TM

variable {S W H} (P : TM S W H)

theorem applyAct_idle {n : ℕ} (c : Conf S W H n) :
    applyAct c (idle c.state (fun k => c.work k (c.workPos k))) = c := by
  ext <;> simp [applyAct, idle, Direction.moveInput, Direction.move]

theorem step_eq_apply (x : Word) (coin : Bool) (c : Conf S W H x.length) :
    P.step x coin c = applyAct c (P.goStutter c.state
       (fun j => readInput x (c.inputPos j)) (fun k => c.work k (c.workPos k)) coin) := by
  cases h : P.out c.state <;> simp [step, goStutter, h, applyAct_idle]

variable {q w h : ℕ}

theorem step_reindex (e : S ≃ Fin (q+1)) (f : W ≃ Fin w) (g : H ≃ Fin h)
    (x : Word) (coin : Bool) (c : Conf S W H x.length) :
    (P.reindex e f g).step x coin (mapConf e f g c) =
      mapConf e f g (P.step x coin c) := by
  cases hout : P.out c.state <;>
    simp [Machine.step, reindex, mapConf, step, applyAct, hout]

theorem run_reindex (e : S ≃ Fin (q+1)) (f : W ≃ Fin w) (g : H ≃ Fin h)
    (x : Word) (coins : CoinTape) (t : ℕ) :
    (P.reindex e f g).run x coins t = mapConf e f g (P.run x coins t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Machine.run_succ, ih]
    exact P.step_reindex _ _ _ _ _ _

theorem out_reindex (e : S ≃ Fin (q+1)) (f : W ≃ Fin w) (g : H ≃ Fin h)
    (x : Word) (coins : CoinTape) (t : ℕ) :
    (P.reindex e f g).output ((P.reindex e f g).run x coins t).state =
       P.out (P.run x coins t).state := by
  rw [run_reindex]
  simp [reindex, mapConf]

theorem prob_reindex (e : S ≃ Fin (q+1)) (f : W ≃ Fin w) (g : H ≃ Fin h)
    (x : Word) (t : ℕ) :
    (P.reindex e f g).acceptanceProbability x t = P.prob x t := by
  simp only [Machine.acceptanceProbability, prob, out_reindex]

theorem space_reindex [Fintype W] (e : S ≃ Fin (q+1)) (f : W ≃ Fin w) (g : H ≃ Fin h)
    (x : Word) (coins : CoinTape) (t : ℕ) :
    (P.reindex e f g).spaceThrough x coins t = P.spaceThrough x coins t := by
  simp only [Machine.spaceThrough, spaceThrough, run_reindex, mapConf]
  exact Fintype.sum_equiv f.symm _ _ fun k => rfl

theorem det_reindex (e : S ≃ Fin (q+1)) (f : W ≃ Fin w) (g : H ≃ Fin h)
    (hp : P.det) : (P.reindex e f g).Deterministic := by
  intro s i v
  simp only [reindex, hp _ _ _]

end TM
end ExactDerandomization.Table

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_Amplification
attribute [-instance] _root_.OAI.ExactDerandomization.Analysis.Affine.frame_NE _root_.OAI.ExactDerandomization.Analysis.Affine.square_punc _root_.OAI.ExactDerandomization.Analysis.Env.pathFin _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Counter.cond_nz _root_.OAI.ExactDerandomization.Counter.marker_left _root_.OAI.ExactDerandomization.Counter.marker_right _root_.OAI.ExactDerandomization.Counter.scan_lt _root_.OAI.ExactDerandomization.Counter.scan_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Two independent finite-coin trials and the inclusion of one-sided in two-sided randomized logspace.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-!
Interleaved parallel two-run one-sided-error amplification for concrete
tables. There is no reset pass: both copies start in fresh configurations.
The input heads and work tapes are duplicated. Each pair of fresh coin bits
supplies one step of each copy; a halted copy stutters and ignores its bits.
-/

namespace ExactDerandomization.Table.TM

variable {S W H : Type} (P : TM S W H)

theorem step_buf (x : Word) (c d : Conf S W H x.length) (p : Bool) :
    P.twice.step x p (join c d none) =
      join c d (P.pend c.state d.state p) := by
  cases e : ans (P.out c.state) (P.out d.state) <;>
    simp [step, pend, twice, join, idle, applyAct, e, Direction.moveInput, Direction.move]

theorem step_exec (x : Word) (c d : Conf S W H x.length) (p q : Bool) :
    P.twice.step x q (join c d (some p)) =
      join (P.step x p c) (P.step x q d) none := by
  rw [step_eq_apply (P:=P), step_eq_apply (P:=P)]

  refine Conf.ext ?_ ?_ ?_ ?_
  · rfl
  · funext j; cases j <;> rfl
  · funext k; cases k <;> rfl
  · funext k; cases k <;> rfl

theorem step_two (x : Word) (c d : Conf S W H x.length) (p q : Bool) :
    P.twice.step x q (P.twice.step x p (join c d none)) =
      join (P.step x p c) (P.step x q d) none := by
  rw [step_buf]
  cases ha : P.out c.state <;> cases hb : P.out d.state
  · rw [show P.pend c.state d.state p = _ from (by simp [pend, ha, hb, ans] :
        P.pend c.state d.state p = some p), step_exec]
  · have h : P.pend c.state d.state p = some p := by simp [pend, ha, hb, ans]
    rw [h, step_exec]
  · have h : P.pend c.state d.state p = some p := by simp [pend, ha, hb, ans]
    rw [h, step_exec]
  · have hp (r : Bool) : P.pend c.state d.state r = none := by simp [pend, ha, hb, ans]
    rw [hp p, step_buf, hp q]
    simp [step, ha, hb]

theorem run_twice (x : Word) (coins : CoinTape) (t : ℕ) :
    P.twice.run x coins (t*2) =
      join (P.run x (ev coins) t) (P.run x (od coins) t) none := by
  induction t with
  | zero =>
    refine Conf.ext ?_ ?_ ?_ ?_
    · rfl
    · funext j; cases j <;> rfl
    · funext k; cases k <;> rfl
    · funext k; cases k <;> rfl
  | succ t ih =>
    rw [show t.succ*2 = t*2+1+1 by omega, run, run, ih, step_two]
    rfl

theorem positions_twice (x : Word) (coins : CoinTape) (s : ℕ) :
    (P.twice.run x coins s).workPos = Sum.elim ((P.run x (ev coins) (s / 2)).workPos)
      ((P.run x (od coins) (s / 2)).workPos) := by
  generalize e : s / 2 = t
  have : s = t*2 ∨ s = t*2+1 := by omega
  rcases this with eq | eq <;> subst s
  · rw [run_twice]; rfl
  · rw [run, run_twice, step_buf]; rfl

theorem out_twice (x : Word) (coins : CoinTape) (t : ℕ) :
    P.twice.out (P.twice.run x coins (t*2)).state =
      ans (P.out (P.run x (ev coins) t).state) (P.out (P.run x (od coins) t).state) := by
  rw [run_twice]; rfl

theorem halts_twice (x : Word) (t : ℕ) (e : P.halts x t) :
    P.twice.halts x (t*2) := by
  intro coins
  obtain ⟨a, ha⟩ := e (ev coins)
  obtain ⟨b, hb⟩ := e (od coins)
  exact ⟨a||b, by rw [out_twice, ha, hb]; rfl⟩

theorem half_le (f : ℕ → ℤ) (s : ℕ) :
    ((Finset.range (s+1)).image (fun t => f (t/2))).card ≤
      ((Finset.range (s/2+1)).image f).card :=
  Finset.card_le_card (by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    simp only [Finset.mem_range] at ht
    exact Finset.mem_image.mpr ⟨t/2, Finset.mem_range.mpr (by omega), rfl⟩)

theorem space_twice [Fintype W] (x : Word) (coins : CoinTape) (t : ℕ) :
    P.twice.spaceThrough x coins t ≤ P.spaceThrough x (ev coins) (t/2)
          + P.spaceThrough x (od coins) (t/2) := by
  simp only [spaceThrough, positions_twice, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  exact add_le_add (Finset.sum_le_sum (fun k _ =>
    half_le (fun r => (P.run x (ev coins) r).workPos k) t))
    (Finset.sum_le_sum (fun k _ => half_le (fun r => (P.run x (od coins) r).workPos k) t))

theorem split_ev (t : ℕ) (f : Flips (t*2)) :
    ev (Machine.extendCoins f) = Machine.extendCoins ((flipSplit t f).1) := by
  funext i
  unfold ev Machine.extendCoins
  by_cases e : i<t
  · have h : i*2<t*2 := by omega
    simp [e,h,flipSplit]
  · have h : ¬(i*2<t*2) := by omega
    simp [e,h]

theorem split_od (t : ℕ) (f : Flips (t*2)) :
    od (Machine.extendCoins f) = Machine.extendCoins ((flipSplit t f).2) := by
  funext i
  unfold od Machine.extendCoins
  by_cases e : i<t
  · have h : i*2+1<t*2 := by omega
    simp [e,h,flipSplit]
  · have h : ¬(i*2+1<t*2) := by omega
    simp [e,h]

theorem prob_losers (x : Word) (t : ℕ) :
    P.prob x t = 1 - (Fintype.card (P.Losers x t) : ℚ) / 2 ^ t := by
  change (((Finset.univ.filter (P.wins x t)).card : ℚ) / 2 ^ t) = _
  have h :
      (Finset.univ.filter (P.wins x t)).card + Fintype.card (P.Losers x t) = 2 ^ t := by
    simp only [Losers, Fintype.card_subtype]
    rw [Finset.card_filter_add_card_filter_not (P.wins x t)]
    simp [Flips]
  have hc : ((Finset.univ.filter (P.wins x t)).card : ℚ) +
      (Fintype.card (P.Losers x t) : ℚ) = 2 ^ t := by exact_mod_cast h
  field_simp
  linarith

theorem prob_twice (x : Word) (t : ℕ) (e : P.halts x t) :
    P.twice.prob x (t*2) = 1 - (1 - P.prob x t)^2 := by
  have losses (f : Flips (t*2)) :
      ¬ (P.twice.wins x (t*2) f) ↔
        ((¬ P.wins x t (flipSplit t f).1) ∧ (¬ P.wins x t (flipSplit t f).2)) := by
    simp only [wins, out_twice, split_ev, split_od]
    obtain ⟨a, ha⟩ := e (Machine.extendCoins (flipSplit t f).1)
    obtain ⟨b, hb⟩ := e (Machine.extendCoins (flipSplit t f).2)
    rw [ha,hb]
    cases a <;> cases b <;> decide
  let ft : P.twice.Losers x (t*2) ≃ P.Losers x t × P.Losers x t :=
    (Equiv.subtypeEquiv (p:=fun f => ¬P.twice.wins x (t*2) f)
      (q:=fun g : Flips t × Flips t =>
        (¬ P.wins x t g.1) ∧ (¬ P.wins x t g.2)) (flipSplit t) losses).trans
        (@Equiv.subtypeProdEquivProd _ _ (fun f => ¬P.wins x t f) (fun f => ¬P.wins x t f))
  rw [prob_losers, prob_losers, Fintype.card_congr ft, Fintype.card_prod,
    Nat.cast_mul, pow_mul]
  ring

end ExactDerandomization.Table.TM

namespace ExactDerandomization
open Table

/-- Amplification on the concrete classes (interleaved trials). -/
theorem RL_subset_BPL : RL ⊆ BPL := by
  intro A hA
  obtain ⟨q,w,h,M,hspace,c,k,hc,runhyp⟩ := hA
  let P := TM.ofMachine M
  let es := @TM.number (TM.PS (Fin (q+1))) _ _
  let ew := Fintype.equivFin (Fin w ⊕ Fin w)
  let eh := Fintype.equivFin (Fin h ⊕ Fin h)
  refine ⟨_, _, _, P.twice.reindex es ew eh, ?_, c*2,k, by positivity, ?_⟩
  · obtain ⟨d, hd, hsp⟩ := hspace
    refine ⟨d*2, by omega, fun x coins t => ?_⟩
    have space (coins : CoinTape) (t : ℕ) :
        P.spaceThrough x coins t ≤ d * Nat.clog 2 (x.length + 2) := by
      rw [← P.space_reindex (.refl _) (.refl _) (.refl _)]
      exact hsp x coins t
    rw [TM.space_reindex]
    refine (P.space_twice x coins t).trans (le_trans (add_le_add (space _ _) (space _ _)) ?_)
    exact le_of_eq (by ring)
  · intro x
    obtain ⟨halt, hy, hn⟩ := runhyp x
    let t := polynomialClock c k x.length
    have hh : P.halts x t := by
      intro coins
      obtain ⟨b,hb⟩ := halt coins
      rw [← P.out_reindex (.refl _) (.refl _) (.refl _)]
      exact ⟨b,hb⟩
    rw [show polynomialClock (c*2) k x.length = t*2 by simp [t, polynomialClock]; ring,
      TM.prob_reindex, P.prob_twice x t hh,
      ← P.prob_reindex (.refl _) (.refl _) (.refl _)]
    refine ⟨fun coins => ?_, fun hx => ?_, fun hx => ?_⟩
    · rw [TM.out_reindex]
      exact P.halts_twice x t hh coins
    · change 2/3 ≤ 1 - (1 - M.acceptanceProbability x t)^2
      refine le_trans ?_ (two_trial_probability_gap (hy hx)
        (M.acceptanceProbability_le_one x t))
      norm_num
    · change 1 - (1 - M.acceptanceProbability x t)^2 ≤ 1/3
      change _ - (_ - M.acceptanceProbability x (polynomialClock c k x.length))^_ ≤ _
      rw [hn hx]
      norm_num

end ExactDerandomization

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ProbabilityHierarchy
attribute [-instance] _root_.OAI.ExactDerandomization.Est.Spray.instDecidableBusy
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

/-! The exact hierarchy. Nat IDs, ordered (strictly forward). -/
namespace ExactDerandomization
noncomputable section
open Finset Analysis
namespace Hie

lemma wt_mm (S : Domain) (C D : Mat) (x) :
    wt S (mm S C D) x = ∑ y∈S, C x y * wt S D y := by
  simp_rw [wt,mm,mul_sum]
  rw [sum_comm]

lemma mm_mv (S:Domain) (C D : Mat) (f : Vec) :
    mv S (mm S C D) f=mv S C (mv S D f) := by
  ext x; simp only [mv,mm,sum_mul,mul_sum,mul_assoc]; rw [sum_comm]

lemma restrict {S S' : Domain} {f k C} (h : SB S S f k C)
    (e : nodes S C ⊆ S') : SB S S' f k C :=
   ⟨h.nn,h.key,h.row,fun x y hk=>by
     obtain ⟨hx,hy,hz⟩ := h.loc x y hk
     exact ⟨e (mem_filter.2 ⟨hx,y,hy,Or.inl hk⟩),
            e (mem_filter.2 ⟨hy,x,hx,Or.inr hk⟩),hz⟩⟩

lemma sb0 (S S' f) : SB S S' f 0 zero := by
  constructor <;> simp [wt,zero]

lemma data_bounds {S S' f k C F} (h : SB S S' f 1 C) (e : SB S S' f k F)
    (hf:0<f) : SB S S' f (k+1) (combine S C F) := by
  have h0 (x y) : 0≤ mm S F C x y :=
    sum_nonneg (fun z _=> mul_nonneg (e.nn x z) (h.nn z y))
  constructor
  · intro x y; exact add_nonneg (h.nn x y) (h0 x y)
  · intro x y
    have hee : mm S F C x y ≤ wt S F x *f := by
       unfold wt mm; rw [sum_mul]
       exact sum_le_sum fun z _=>mul_le_mul_of_nonneg_left
                     (by simpa using h.key z y) (e.nn x z)
    have ht := e.row x
    change C x y+mm S F C x y≤_
    nlinarith [h.key x y]
  · intro x
    have hz : wt S (mm S F C) x ≤ wt S F x := by
      rw [wt_mm]; unfold wt
      apply sum_le_sum
      intro y _
      exact (mul_le_mul_of_nonneg_left (h.row y) (e.nn x y)).trans_eq (by simp)
    simp only [wt,combine,Pi.add_apply, sum_add_distrib]
    change wt S C x+wt S (mm S F C) x ≤ _
    linarith [h.row x,e.row x]
  · intro x y he
    by_cases hx: 0<C x y
    · exact h.loc x y hx
    change 0<C x y+_ at he
    have hp : 0 < mm S F C x y := by linarith
    obtain ⟨z,hz,ht⟩ : ∃ z∈S, 0<F x z*C z y := by
      by_contra! hn
      exact (not_lt_of_ge (show mm S F C x y≤0 from sum_nonpos hn)) hp
    have hs := (mul_pos_iff.mp ht).resolve_right (by have:=h.nn z y; grind)
    obtain ⟨h1,h2,h3⟩ := h.loc z y hs.2
    obtain ⟨h4,h5,h6⟩ := e.loc x z hs.1
    exact ⟨h4,h2,h6.trans h3⟩

lemma Qnn (t) : 0≤Q t :=
    (le_max_left _ _).trans (shoulder_spec A A t (by norm_num [A])).1
lemma Qhi (t) : Q t ≤ max 0 (t-A) :=
    (shoulder_spec A A t (by norm_num [A])).2
lemma Qlo (t) : t-2*A≤Q t :=
    le_trans (b:=max 0 (t-A-A)) (by grind)
       (shoulder_spec A A t (by norm_num [A])).1
lemma Qic : Ic 5 Q := shoulder_ic A A (by norm_num [A])

lemma Fbounds {f G g} (hp : 0<f) (h : ∀ x, in01 (g x)) (x y) :
    0≤ correct f G g x y ∧
       correct f G g x y ≤ max 0 (G x y-A*f) := by
  unfold correct
  have hn := Qnn (G x y/f)
  have hk := h y
  refine ⟨mul_nonneg (mul_nonneg (le_of_lt hp) hn) hk.1,?_⟩
  have hu := mul_le_mul_of_nonneg_left hk.2
                        (show 0≤f*Q (G x y/f) by positivity)
  rw [mul_one] at hu
  have e := Qhi (G x y/f)
  have hs := mul_le_mul_of_nonneg_left e (le_of_lt hp)
  have hz : f*(G x y/f-A)=G x y-A*f := by field_simp
  rcases le_total 0 (G x y/f-A) with he|he
  · rw [max_eq_right he,hz] at hs
    exact (hu.trans hs).trans (le_max_right _ _)
  · rw [max_eq_left he,mul_zero] at hs
    exact (hu.trans hs).trans (le_max_left _ _)

lemma Fle {f G g} (hp : 0<f) (h : ∀ x,in01 (g x)) {x y} (e : 0≤G x y) :
    correct f G g x y ≤ G x y := by
  refine le_trans (Fbounds hp h x y).2 (max_le e ?_)
  have : 0 ≤ A*f := mul_nonneg (by norm_num [A]) (le_of_lt hp)
  linarith

lemma Fsb {f G g S S' k} (hp : 0<f) (h : ∀ x,in01 (g x)) (e : SB S S' f k G) :
    SB S S' f k (correct f G g) := by
  have he (x y) := Fle hp h (e.nn x y)
  exact ⟨fun x y=> (Fbounds hp h x y).1,fun x y=> le_trans (he x y) (e.key x y),
    fun x=> le_trans (sum_le_sum (fun i _=>he x i)) (e.row x),
    fun x y hh=>e.loc x y (lt_of_lt_of_le hh (he x y))⟩

lemma Fgrow {S S' f k C} {F F' g g'} (h : SB S S' f k C) (hp : 0<f)
    (e : ∀ x,0 ≤ g x) (hg : g ≤ g') (ht : F≤F') :
    correct f (combine S C F) g ≤ correct f (combine S C F') g' := by
  intro x y
  have hu : combine S C F x y≤ combine S C F' x y := by
    exact add_le_add_right (
    sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (ht x i) (h.nn i y)) _
  have he := (Qic _ _ (div_le_div_of_nonneg_right hu (le_of_lt hp))).1
  exact mul_le_mul (mul_le_mul_of_nonneg_left he (le_of_lt hp))
          (hg y) (e y) (mul_nonneg (le_of_lt hp) (Qnn _))

lemma csr {f C g S S'} (hp : 0<f) (h : ∀ x,in01 (g x)) (hc : SB S S' f 1 C) (t : ℕ) :
    SB S S' f t (adjust S f g C t) := by
  induction t with
  | zero=> simpa [adjust] using sb0 S S' f
  | succ t ih=>
    simpa [adjust] using Fsb hp h (data_bounds hc ih hp)

lemma mono_steps {f C g S S'} (hp : 0<f) (h : ∀ x,in01 (g x)) (hc : SB S S' f 1 C) :
    Monotone (adjust S f g C) := by
  apply monotone_nat_of_le_succ; intro t
  induction t with
  | zero=> exact (csr hp h hc 1).nn
  | succ t ih=> exact Fgrow hc hp (fun i=>(h i).1) le_rfl ih

lemma substochastic {f S C g S'} (hp : 0<f) (h : ∀ x,in01 (g x)) (hc : SB S S' f 1 C)
    (t : ℕ) :
    let F := adjust S f g C t
    SB S S' ((t+1:ℕ)*f) 1 (residual S C F) ∧
    (∀ x y, 0<F x y → A*f ≤ residual S C F x y) := by
  let F:=adjust S f g C t
  have he := csr hp h hc t; change SB S S' f t F at he
  have hv := data_bounds hc he hp
  let H:=combine S C F
  have hsub (x y) : F x y ≤ max 0 (H x y-A*f) := by
    have he := mono_steps hp h hc (show t≤t+1 by omega)
    exact le_trans (he x y) (Fbounds hp h x y).2
  let T:=residual S C F
  have hk (x y) : T x y=H x y-F x y := rfl
  have hm (x y) (hg:0<F x y) : A*f ≤ T x y := by
    rw [hk]; have he := hsub x y
    grind
  refine ⟨?_,hm⟩
  have hu (x y) : T x y ≤ H x y := by rw [hk]; exact sub_le_self _ (he.nn _ _)
  constructor
  · intro x y
    rcases le_total (F x y) 0 with h0|h0
    · change 0≤T x y
      have eh : 0≤H x y:=hv.nn x y
      rw [hk]; linarith
    · rcases eq_or_lt_of_le h0 with h'|h'
      · change 0≤T x y
        rw [hk,← h',sub_zero]; exact hv.nn x y
      · exact le_trans (mul_nonneg (by norm_num [A]) (le_of_lt hp)) (hm x y h')
  · intro x y
    simpa using le_trans (hu x y) (hv.key x y)
  · intro x
    have h1 : wt S (mm S F C) x≤ wt S F x := by
      rw [wt_mm]
      exact sum_le_sum fun i _=>by simpa using
          mul_le_mul_of_nonneg_left (hc.row i) (he.nn x i)
    have e : wt S T x=wt S C x+wt S (mm S F C) x-wt S F x := by
      simp [T,residual,wt,combine,sum_sub_distrib,sum_add_distrib]
    change wt S T x≤_
    rw [e]; linarith [hc.row x]
  · intro x y hi; exact hv.loc x y (lt_of_lt_of_le hi (hu x y))

end Hie
end
end ExactDerandomization

end

section

namespace ExactDerandomization
noncomputable section
namespace Hie
open Analysis Finset

lemma transfer_diff {S f g C} (hc : Step S f C) (hf : 0<f) (hg : ∀ i,in01 (g i))
    (n x y : ℕ) : diff S f g C (n+1) x y ≤ 5 * mm S (diff S f g C n) C x y := by
  let v t := combine S C (adjust S f g C t) x y
  let h t := diff S f g C t x y
  have H : 0 ≤ mm S (diff S f g C n) C x y :=
     sum_nonneg fun i _=> mul_nonneg (sub_nonneg.2 (mono_steps hf hg hc n.le_succ x i)) (hc.nn i y)
  have hdiff : v (n+1)-v n = mm S (diff S f g C n) C x y := by
    simp only [v,diff,combine,Pi.add_apply,Pi.sub_apply,mm,sum_sub_distrib,sub_mul]
    ring
  have he : v n/f ≤ v (n+1)/f := div_le_div_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨h1,h2⟩ := Qic _ _ he
  have hu : h (n+1)=f*(Q (v (n+1)/f)-Q (v n/f))*g y := by
    change f*_ *_-f*_ *_=_; ring
  change h (n+1) ≤ _
  have hv : f*(v (n+1)/f - v n/f)=mm S (diff S f g C n) C x y := by rw [← hdiff]; field_simp
  rw [hu]
  have hh := mul_le_mul_of_nonneg_left (hg y).2
       (show 0≤f*(Q (v (n+1)/f)-Q (v n/f)) by exact mul_nonneg (le_of_lt hf) (sub_nonneg.2 h1))
  have ht := mul_le_mul_of_nonneg_left h2 (le_of_lt hf)
  linarith

lemma sub_choose (S : Domain) (y k : ℕ) :
    ∑ x∈sub S y, ((sub S x).card.choose k : ℝ) = ((sub S y).card.choose (k+1) : ℝ) := by
  induction y with
  | zero => simp [sub]
  | succ y ih =>
    by_cases he:y∈ S
    · have e : sub S (y+1)=insert y (sub S y) := by ext x; simp [sub]; grind
      have hu : y∉sub S y := by simp [sub]
      rw [e,sum_insert hu,ih,card_insert_of_notMem hu]
      push_cast [Nat.choose]
      ring
    · rw [show sub S (y+1)=sub S y by ext x; simp [sub]; grind]
      exact ih

lemma factorial {S f g C} (hc : Step S f C) (hf : 0<f) (hg : ∀ i,in01 (g i))
    (T x y : ℕ) : diff S f g C T x y ≤ f*((5/A)^T/T.factorial) := by
  let U t := adjust S f g C t
  let R := residual S C (U (T+1))
  let M := S.filter (fun y=>0<U (T+1) x y)
  obtain ⟨hsb,hmin⟩ := substochastic hf hg hc (T+1)
  have hcap : M.card*(A*f) ≤ (1:ℝ) := by
    calc
     (M.card:ℝ)*(A*f) = ∑ _y ∈ M, A*f := by simp
     _ ≤ ∑ i∈M, R x i := sum_le_sum fun i hi=>hmin x i (mem_filter.1 hi).2
     _ ≤ ∑ i∈S,R x i := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun i _ _=>hsb.nn x i
     _ ≤ 1 := hsb.row x
  let D t := diff S f g C t
  have HD (t z) : 0≤D t x z := sub_nonneg.2 (mono_steps hf hg hc (Nat.le_add_right _ 1) x z)
  have E (t : ℕ) (h : t ≤ T) :
       ∀ y, D t x y ≤ f * (5*f)^t * ((sub M y).card.choose t) := by
    induction t with
    | zero =>
      have hp := (csr hf hg hc 1).key
      intro y
      simp
      simpa [D,diff,zero,adjust] using hp x y
    | succ t ih =>
      intro y
      refine le_trans (transfer_diff hc hf hg t x y) ?_
      have he : mm S (D t) C x y = ∑ i∈sub M y, D t x i*C i y := by
        have ht : sub M y ⊆ S:= fun z hz=> (mem_filter.1 (mem_filter.1 hz).1).1
        apply (sum_subset ht ?_).symm
        intro z hz hy
        by_cases H: 0<D t x z
        · have hk : 0<U (T+1) x z := by
            have ht : 0 ≤ U t x z:=(csr hf hg hc t).nn x z
            have hu : U (t+1) x z≤U (T+1) x z:=mono_steps hf hg hc (by omega) x z
            change 0<U (t+1) x z-U t x z at H
            linarith
          have hv : y≤z := by
            by_contra! hv
            exact hy (mem_filter.2 ⟨mem_filter.2 ⟨hz,hk⟩,hv⟩)
          have hs : C z y=0 := by
            by_contra e
            have hi := (hc.loc z y (lt_of_le_of_ne (hc.nn _ _) (Ne.symm e))).2.2
            omega
          simp [hs]
        · have h0 : D t x z=0:=le_antisymm (le_of_not_gt H) (HD t z)
          simp [h0]
      change 5*mm S (D t) C x y ≤ _
      rw [he,mul_sum]
      calc
       _ ≤ ∑ i∈sub M y, f*(5*f)^(t+1) * ((sub M i).card.choose t) := by
          apply sum_le_sum; intro i _
          have ht := ih (by omega) i
          rw [pow_succ]
          calc
            _ ≤ 5*(D t x i*f) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (by simpa using hc.key i y) (HD t i)) (by norm_num)
            _ ≤ 5*(f*(5*f)^t*((sub M i).card.choose t)*f) := by gcongr
            _ = _ := by ring
       _ = _ := by rw [← mul_sum,sub_choose]
  refine le_trans (E T le_rfl y) ?_
  let n : ℕ := (sub M y).card
  have he := Nat.choose_le_pow_div (α:=ℝ) T n
  have ht : 5*f*(n:ℝ) ≤ 5/A := by
    have hu : (n:ℝ) ≤ M.card := Nat.cast_le.mpr (card_le_card (filter_subset ..))
    unfold A at *; nlinarith
  change f*(5*f)^T*(n.choose T) ≤ _
  have hF := pow_le_pow_left₀ (show 0≤ 5*f*(n:ℝ) by positivity) ht T
  calc _ ≤ f*(5*f)^T*((n:ℝ)^T/T.factorial) := by gcongr
       _ = f*((5*f*(n:ℝ))^T/T.factorial) := by ring
       _ ≤ _ := by gcongr

lemma can_cut : ∃ T : ℕ, kOK T := by
  have h := FloorSemiring.tendsto_pow_div_factorial_atTop (5/A)
  obtain ⟨b,hb⟩ := Filter.eventually_atTop.1
      (h.eventually_lt_const (show 0<(1/1024:ℝ) by norm_num))
  exact ⟨b+1,Nat.zero_lt_succ _,le_of_lt (hb _ (Nat.le_succ b))⟩

lemma good_col {S f g C T} (hc : Step S f C) (hf : 0<f) (hg : ∀ i,in01 (g i))
    (ht : kOK T) (x y : ℕ) (h : g y=1) :
    residual S C (adjust S f g C T) x y ≤ good*f := by
  let F:=adjust S f g C T
  let w:=combine S C F x y
  have he := le_trans (factorial hc hf hg T x y)
      (mul_le_mul_of_nonneg_left ht.2 (le_of_lt hf))
  change correct _ _ _ _ _-F x y ≤ _ at he
  change w-F x y≤_
  have hh := mul_le_mul_of_nonneg_left (Qlo (w/f)) (le_of_lt hf)
  change f*Q (w/f)*g y - F x y ≤ f*_ at he
  have hs : f*(w/f)=w := by field_simp
  rw [h] at he
  unfold good A at *
  linarith

end Hie
end
end ExactDerandomization

end

section

namespace ExactDerandomization
noncomputable section
namespace Hie
open Analysis Finset

lemma gate_mem (z v) : in01 (gate z v) := by
  obtain ⟨h,e⟩ := rising_mem (eta z) (2*eta z) v
  unfold in01 gate; constructor <;> linarith
lemma gate_full {z : ℝ} (h:0<z) (v) (e:v≤eta z) : gate z v=1 := by
  unfold gate; rw [rising_bot _ e]; simp
  unfold eta; linarith
lemma gate_shut {z : ℝ} (h:0<z) (v) (e:2*eta z≤v) : gate z v=0 := by
  unfold gate; rw [rising_top _ e]; simp
  unfold eta; linarith

variable {n : ℕ} [Fact n.Prime]

lemma tally_eq (l) (S : Domain) (s : Channel n) : tally l S s=∑ i∈S,ind l i s := by
  unfold tally retain ind
  rw [card_filter]; push_cast; rfl

lemma injNat (S : Domain) (h : legal n S) : Set.InjOn (fun i:ℕ=>(i:ZMod n)) ↑S := by
  intro i hi j hj e; have he:=congrArg ZMod.val e
  simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.1 (h hi)),
         Nat.mod_eq_of_lt (mem_range.1 (h hj))] using he

lemma tally_av (l) (S : Domain) :
    av (fun i : Channel n=> tally l S i)=S.card*pct n l := by
  simp only [tally_eq,av_sum,marginal,sum_const,nsmul_eq_mul]
lemma tally_var (l) (S:Domain) (h:legal n S) :
    var2 (fun i:Channel n=>tally l S i)≤S.card*pct n l := by
  simp only [tally_eq]; exact (count_var _ _ (injNat S h) _).2

lemma tally_cond {S: Domain} (h:legal n S) {j k : ℕ} (e : 2^k≤n)
    (x : ℕ) (hx:x<n) :
    atP j (x:ZMod n) (tally k S) ≤ 1+S.card*(32*rate k) := by
  have he (i) (hi : i∈S) :
      atP j (x:ZMod n) (ind k i)≤ 32*rate k+(if i=x then 1 else 0) := by
    rcases eq_or_ne i x with h'|h'
    · rw [h',ite_eq_left rfl]
      unfold atP
      have H : 1 ≤ 32*rate k+1 := by have:=rate_pos k; linarith
      refine le_trans (b:=av (fun _ : pc n j=>1)) (av_mono (fun i=>?_)) ?_
      · dsimp only [ind]; split <;> linarith
      rw [av_const]; exact H
    · rw [ite_eq_right h',add_zero]
      have hk : (i:ZMod n)≠x := fun he=> h' (injNat (range n) (subset_refl _) (h hi) (mem_range.2 hx) he)
      have hu := (pairMean (k:=j) (j:=k) hk).1
      linarith [(pct_bounds e).2]
  have hu := sum_le_sum (s:=S) he
  unfold atP
  simp only [tally_eq,av_sum]
  simp only [atP] at hu
  refine le_trans hu ?_
  by_cases hx:x∈S <;> simp [sum_add_distrib,hx] <;> linarith

lemma gate_bound {z : ℝ} (hp:0<z) {l : ℕ} (hl : 2^l≤n)
    {K j : ℕ} {G S r} (hg : ∀ x y, 0≤G x y) (hr : ∀ x, wt S G x ≤ r)
    (h : legal n S) {x y : ℕ} (hy:y<n)
    (he : (1+32*r/eta z)*128 ≤ (K+1:ℝ)) :
    atP j (y:ZMod n) (cost S G l K x z) ≤ 1/128 := by
  let d := rate l
  have hd : 0<d := rate_pos _
  have hz : 0 < eta z := div_pos hp (by norm_num)
  let W := S.filter (fun i=> eta z*d<G x i)
  have hh : (W.card:ℝ)*(eta z*d) ≤ r := by
    refine le_trans (b:=∑ i∈W,G x i) ?_ (le_trans (b:=wt S G x) ?_ (hr x))
    · rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun i hi=>le_of_lt (mem_filter.1 hi).2
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun i _ _=>hg _ _
  have h1 (s : Channel n) : (↑K+1:ℝ)*cost S G l K x z s≤ tally l W s := by
    unfold cost
    split
    · unfold tally; simp
    · next e=>
      have he : eta z < panel_rank S G l K x s := lt_of_not_ge (fun h=>e (gate_full hp _ h))
      have ht := (rank_gt (le_of_lt hz)).1 he
      have hu : (((retain l S s).filter fun i=> eta z < G x i/rate l))=retain l W s := by
        ext i; simp only [retain,W,mem_filter,lt_div_iff₀ (rate_pos l),d]; tauto
      rw [hu] at ht; rw [mul_one]; unfold tally
      exact_mod_cast (show K+1≤ _ from ht)
  have h2 : (K+1:ℝ)*atP j (y:ZMod n) (cost S G l K x z)≤atP j (y:ZMod n) (tally l W) := by
    unfold atP; rw [← av_cmul]
    exact av_mono fun i=>h1 _
  have hs : atP j (y:ZMod n) (tally l W) ≤ 1+32*r/eta z := by
    refine le_trans (tally_cond (fun i hi=> h (mem_filter.1 hi).1) hl _ hy) ?_
    apply add_le_add_right
    rw [le_div_iff₀ hz]; dsimp only [d] at hh <;> linarith
  have hw : (0:ℝ)<K+1 := by positivity
  apply le_of_mul_le_mul_left _ hw
  linarith

end Hie
end
end ExactDerandomization

end

section

namespace ExactDerandomization
noncomputable section
namespace Hie
open Analysis Finset

variable {n : ℕ} [Fact n.Prime]

lemma mark_mem (S G l K x y) (s : Channel n) : in01 (mark S G l K x y s) := by
  unfold mark light throttle
  obtain ⟨h,e⟩ := rising_mem delta (2*delta) (G x y/rate l)
  obtain ⟨w,v⟩ := gate_mem delta (panel_rank S G l K x s)
  exact ⟨mul_nonneg h w,(mul_le_mul e v w (zero_le_one)).trans_eq (by ring)⟩

lemma score_mem (S G l K J y) (s t : Channel n) :
    in01 (score S G l K J y s t) :=
  ⟨rank_nn _ _ _,rank_le (by norm_num) fun i _=>(mark_mem ..).2⟩

lemma expect_mem {α : Type} [Fintype α] [Nonempty α] {f : α → ℝ}
    (h : ∀ x, in01 (f x)) : in01 (av f) :=
  ⟨av_nonneg _ (fun x=>(h x).1),le_trans
    (av_mono (f:=f) (g:=fun _=>1) (fun i=>(h i).2)) (le_of_eq (av_const _))⟩
lemma U_mem (S G l K J y) : in01 (U n S G l K J y) :=
    expect_mem fun _=>expect_mem fun _=>score_mem ..

lemma rfull (t) (h:2*delta ≤ t) : light t=1 := rising_top (by norm_num [delta,A]) h
lemma rzero (t) (h:t≤delta) : light t=0 := rising_bot (by norm_num [delta,A]) h

lemma U_light (l K J y : ℕ) (S G) :
    (J+1:ℝ)*U n S G l K J y ≤ (rowlo S G l y).card*pct n l := by
  have he (s t : Channel n) :
      (J+1:ℝ)*score S G l K J y s t ≤ tally l (rowlo S G l y) s := by
    let f := score S G l K J y s t
    change _*f ≤ _
    obtain ⟨h1,h2⟩ := score_mem S G l K J y s t
    change _ ≤ f at h1; change f ≤ _ at h2
    rcases h1.eq_or_lt with e|e
    · rw [← e]; unfold tally; simp
    have hi := rank_gt (s:=retain l S s) (f:=fun i=>mark S G l K i y t)
                    (le_refl (0:ℝ))|>.1 e
    have ht : J<(retain l (rowlo S G l y) s).card := by
      apply lt_of_lt_of_le hi (card_le_card ?_)
      intro i he
      simp only [retain,rowlo,mem_filter] at *
      refine ⟨⟨he.1.1,?_⟩,he.1.2⟩
      by_contra! h
      have hk : light (G i y/rate l)=0 := rzero _ ((div_le_iff₀ (rate_pos l)).mpr h)
      have hh := he.2
      simp [mark,hk] at hh
    have hh : (J+1:ℝ) ≤ tally l (rowlo S G l y) s := by
      unfold tally; exact_mod_cast ht
    nlinarith
  dsimp only [U,atP]
  rw [← av_cmul]
  have hk : ∀ (t:Channel n),
       (J+1:ℝ)*av (fun s=>score S G l K J y s t) ≤ (rowlo S G l y).card*pct n l := by
    intro t; rw [← av_cmul,← tally_av]
    exact av_mono fun i=>he i t
  exact le_trans (av_mono (f:=_) (g:=fun (_:pc n l)=> (rowlo S G l y).card*pct n l)
                  (fun i=>hk _)) (le_of_eq (av_const _))

lemma U_heavy {S S' G k l} (he:legal n S) (hr : SB S S' (rate l) k G) (hl : 2^l ≤ n)
    (K J y : ℕ) (hy:y∈S)
    (hK : (1+32*k / eta delta)*128≤(K+1:ℝ))
    (hJ : limitJ J ≤ (rowhi S G l y).card*rate l) :
    (9/10 : ℝ) ≤ U n S G l K J y := by
  let W:=rowhi S G l y
  let z i (t:pc n l) := cost S G l K i delta (openP l (y:ZMod n) t)
  let T (s:Channel n) := tally l W s
  let m:= (W.card:ℝ)*pct n l
  have hu : limitJ J ≤ m := le_trans hJ
           (mul_le_mul_of_nonneg_left (pct_bounds hl).1 (Nat.cast_nonneg _))
  have hm : 128 ≤ m := by unfold limitJ at hu; linarith
  have hm0 : 0 < m := by linarith
  let loss (s:Channel n) (t : pc n l) := ∑ i∈retain l W s,z i t
  let v s t := score S G l K J y s (openP l (y:ZMod n) t)
  have hh (s : Channel n) t :
      m^2*(1-v s t) ≤ 4*(T s-m)^2 + 4*m*loss s t := by
    let B:=retain l W s
    let S0 := B.filter fun i=> throttle S G l K i (openP l (y:ZMod n) t) delta=1
    have e : loss s t=T s - S0.card := by
      have he (i) : z i t=1-(if throttle S G l K i (openP l (y:ZMod n) t) delta=1 then 1 else 0) := by
        dsimp [z,cost]; split <;> norm_num
      simp only [loss,T,tally, S0,B, he,card_filter,sum_sub_distrib,sum_const,nsmul_eq_mul, mul_one]
      push_cast; rfl
    have h1 : 0 ≤ v s t := (score_mem ..).1
    have h2 : 0 ≤ loss s t := sum_nonneg fun i _=>by unfold z cost; split <;> norm_num
    by_cases ht : T s < m/2
    · nlinarith [sq_nonneg m,mul_nonneg (sq_nonneg m) h1]
    by_cases hv : m/4 < loss s t
    · nlinarith [sq_nonneg (T s-m),mul_nonneg (sq_nonneg m) h1]
    have ha : 1 ≤ v s t := by
      have hg : J<S0.card := by
        have hk : (J:ℝ)< S0.card := by unfold limitJ at hu; linarith
        exact_mod_cast hk
      apply (rank_ge (s:=retain l S s) (f:=fun i=>mark S G l K i y (openP l (y:ZMod n) t))
                (show (0:ℝ)<1 by norm_num)).2 (lt_of_lt_of_le hg (card_le_card ?_))
      intro i hi
      simp only [retain,S0,B,W,rowhi,mark,mem_filter] at *
      obtain ⟨⟨⟨h,k⟩,ha⟩,he⟩ := hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨h, ha⟩, ?_⟩
      rw [he, rfull _ ((le_div_iff₀ (rate_pos l)).2 k),mul_one]
    nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg m),sq_nonneg (T s-m)]
  have hc : U n S G l K J y=av (fun t=> av (fun s=>v s t)) := rfl
  have ht : av T=m := tally_av ..
  have hv2 : av (fun s=>(T s -m)^2) ≤ m := by
    rw [← ht]
    exact le_trans (tally_var l W (fun i e=>he (mem_filter.1 e).1)) (le_of_eq ht.symm)
  have hz : av (fun t=>av fun s=> loss s t) ≤ m/128 := by
    rw [av_swap]
    have e1 (s) : av (loss s) ≤ T s /128 := by
      have hh (i) : av (z i) ≤ 1/128 := gate_bound (by norm_num [delta,A])
         hl hr.nn hr.row he (mem_range.1 (he hy)) hK
      unfold loss
      rw [av_sum]
      refine le_trans (sum_le_sum (fun i _=>hh i)) (le_of_eq ?_)
      simp [T,tally] <;> ring
    rw [← ht,← av_div]
    exact av_mono (fun s=>e1 s)
  have H : av (fun t=>av fun s=>m^2*(1-v s t)) ≤
      av (fun t=>av fun s=>4*(T s-m)^2+4*m*loss s t) :=
      av_mono fun t=>av_mono fun s=>hh s t
  simp only [av_cmul,av_add,av_sub,av_const] at H
  rw [hc]
  by_contra! ht
  set V := av (fun t=> av (fun s=>v s t))
  have hg : m*m*(1-V) ≤4*m+4*m*(m/128) := by
    nlinarith [mul_le_mul_of_nonneg_left hz (show 0≤4*m by positivity)]
  nlinarith [mul_pos (show 0<(9/10-V) by linarith)
                           (show 0 < m^2 by positivity)]

end Hie
end
end ExactDerandomization

end

section

namespace ExactDerandomization
noncomputable section
namespace Hie
open Analysis Finset

lemma exists_const : Nonempty Const := by
  obtain ⟨T,hT⟩ := can_cut
  let M := 16*(T+1)+1
  obtain ⟨K,hK⟩ := exists_nat_ge ((1+32*(T+1)/eta delta)*128)
  obtain ⟨J,hJ⟩ := exists_nat_ge (64*M*(T+1:ℝ)^2/delta)
  refine ⟨⟨T,K,J,M,hT,by linarith,Nat.lt_succ_self _,?_⟩⟩
  unfold delta A at *; linarith

variable (n : ℕ) [Fact n.Prime]

lemma gamma_mem (t) : in01 (gamma t) := by
  obtain ⟨e,h⟩ := rising_mem (1/2) (4/5) t
  unfold in01 gamma; constructor <;> linarith
lemma gamma_anti : Antitone gamma := by
  intro x y h; have e := (rising_ic (a:=1/2) (b:=4/5) (by norm_num)) x y h
  unfold gamma; linarith [e.1]
lemma gamma_full {x} (h:x≤1/2) : gamma x=1 := by rw [gamma,rising_bot (by norm_num) h]; simp
lemma gamma_stop {x} (h:4/5≤x) : gamma x=0 := by rw [gamma,rising_top (by norm_num) h]; simp

namespace Stg
variable {n} (P : Stg)

variable (n)

theorem V_recur (k x) :
    P.probed n (k+1) x = max (P.probed n k x) (P.testU n k x) := rfl
lemma V_mem (k x) : in01 (P.probed n k x) := by
  induction k with
  | zero=> change in01 0; unfold in01; norm_num
  | succ k ih=>
    obtain ⟨e,h⟩ := ih
    have hk : in01 (P.testU n k x):=U_mem ..
    rw [V_recur]; unfold in01 at *; grind

lemma V_mono : Monotone (P.probed n) := by
  apply monotone_nat_of_le_succ; intro k x
  rw [V_recur]; exact le_max_left _ _
lemma prob_inc (k x) : P.probed n k x ≤ ∑ j∈range k, P.testU n j x := by
  induction k with
  | zero => simp [probed,pilots]
  | succ k ih =>
    rw [V_recur,sum_range_succ]
    have ht : 0 ≤ P.testU n k x := (U_mem ..).1
    have hs := (P.V_mem n k x).1
    grind

lemma pilot_bounds {S'} (h : SB P.S S' P.f 1 P.C) (k : ℕ) :
    SB P.S S' P.f k (P.pilots n k).E := by
  induction k with
  | zero=> simpa [pilots] using sb0 P.S S' P.f
  | succ k ih=>
    simpa only [probed,pilots,f,update,Nat.cast_add,Nat.cast_one] using
      Fsb (g:=fun x=> gamma (P.probed n (k+1) x)) (rate_pos _) (fun x=>gamma_mem _)
             (data_bounds h ih (rate_pos _))

lemma tbounds {S'} (h : SB P.S S' P.f 1 P.C) (k : ℕ) :
    SB P.S S' P.f (k+1:ℝ) (P.testG n k) :=
   data_bounds h (P.pilot_bounds n h k) (rate_pos _)
lemma cbounds {S'} (h : SB P.S S' P.f 1 P.C) (k : ℕ) :
    SB P.S S' P.f k (P.corr n k) :=
    csr (rate_pos _) (fun _=>gamma_mem _) h k

lemma cpilot {S'} (h : SB P.S S' P.f 1 P.C) {k : ℕ} (hk:k≤P.p.T) :
    P.corr n k≤ (P.pilots n k).E := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    refine Fgrow h (rate_pos _) (g:=P.gm n P.p.T) (g':=P.gm n (k+1)) (fun _=>(gamma_mem _).1)
                     ?_ (ih (by omega))
    exact fun x=>gamma_anti (P.V_mono n hk x)

lemma dbounds {S'} (h : SB P.S S' P.f 1 P.C) :
    SB P.S S' ((P.p.T+1:ℕ)*P.f) 1 (P.D n) :=
    (substochastic (rate_pos _) (fun _=> gamma_mem _) h P.p.T).1

lemma columns (he : legal n P.S) (h : Step P.S P.f P.C) (hl:2^P.i ≤ n)
    {k x : ℕ} (hk:k<P.p.T) (hx:x∈P.S) (hg:0<P.gm n (k+1) x) :
    (rowhi P.S (P.testG n k) P.i x).card*P.f ≤ limitJ P.p.J := by
  by_contra! e
  have hn : ((k:ℝ)+1)<=P.p.T := by exact_mod_cast (show k+1≤ P.p.T from hk)
  have hK := P.p.KOK
  have hs := U_heavy he (P.tbounds n h k) hl P.p.K P.p.J x hx (by unfold eta delta A at *; linarith) (le_of_lt e)
  have ht := le_max_right (P.probed n k x) (P.testU n k x)
  have hh : P.gm n (k+1) x=0 := by
    unfold gm; rw [V_recur,gamma_stop]
    unfold testU at ht ⊢; linarith
  linarith

lemma cols (he : legal n P.S) (h : Step P.S P.f P.C) (hl:2^P.i ≤ n)
    {k x : ℕ} (hk:k<P.p.T) (hx:x∈P.S) (hg:0<P.gm n P.p.T x) :
    (rowhi P.S (P.nextG n k) P.i x).card*P.f ≤ limitJ P.p.J := by
  have hp := P.columns n he h hl hk hx
                        (lt_of_lt_of_le hg (gamma_anti (P.V_mono n hk x)))
  have hu i j : P.nextG n k i j≤ P.testG n k i j := add_le_add_right
     (sum_le_sum fun z _=>mul_le_mul_of_nonneg_right (P.cpilot n h hk.le i z) (h.nn z j)) _
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_))
              (le_of_lt (rate_pos _))) hp
  intro j hj; obtain ⟨e,hj⟩ := mem_filter.1 hj; exact mem_filter.2 ⟨e,hj.trans (hu ..)⟩

private lemma mark_sum (P : Stg) (n : ℕ) [Fact n.Prime]
    (h : Step P.S P.f P.C) (k : ℕ) :
    ∑ x∈P.S, ((rowlo P.S (P.testG n k) P.i x).card:ℝ) * (delta * P.f) ≤
      (nodes P.S P.C).card*((k:ℝ)+1) := by
  let A0:=nodes P.S P.C
  let G:=P.testG n k
  have he := P.tbounds n (restrict h (subset_refl A0)) k
  have hf:=rate_pos P.i
  have hu (x) : rowlo P.S G P.i x ⊆ A0 := by
    intro i hi; obtain ⟨e,hi⟩:=mem_filter.1 hi
    have ht : 0< G i x:=lt_trans (by unfold delta A; positivity) hi
    exact (he.loc i x ht).1
  calc _ ≤ ∑ x∈P.S,∑ y∈A0,G y x := by
         apply sum_le_sum; intro x hx
         refine le_trans (b:=∑ y∈rowlo P.S G P.i x,G y x) ?_ (sum_le_sum_of_subset_of_nonneg
              (hu x) fun y _ _=>he.nn y x)
         change ↑(rowlo P.S G P.i x).card*(delta*P.f) ≤ _
         rw [← nsmul_eq_mul,←sum_const]
         exact sum_le_sum fun i h=>le_of_lt (mem_filter.1 h).2
       _ ≤ _ := by
         rw [sum_comm,← nsmul_eq_mul,←sum_const]
         exact sum_le_sum fun i _=> he.row i

lemma rare (h : Step P.S P.f P.C) (hl : 2^P.i≤n) :
    (P.active n).card*P.p.M ≤ (nodes P.S P.C).card := by
  let U0:=nodes P.S P.C
  let T:=P.p.T
  let J:ℝ := ↑P.p.J+1
  let d:ℝ := delta*J/64
  have hd : 0 < d := by dsimp [d,J,delta,A] <;> positivity
  have H (x) (hx:x∈P.active n) : d ≤
       ∑ k ∈ range T, ((rowlo P.S (P.testG n k) P.i x).card:ℝ)*(delta*P.f) := by
    have hz := (mem_filter.mp hx).2
    have hu := P.prob_inc n T x
    have he (k : ℕ) : P.testU n k x*(4*d) ≤
          ((rowlo P.S (P.testG n k) P.i x).card:ℝ)*(delta*P.f) := by
      have e := U_light (n:=n) P.i P.p.K P.p.J x P.S (P.testG n k)
      have hk := mul_le_mul_of_nonneg_left (pct_bounds hl).2
          (show 0 ≤ ((rowlo P.S (P.testG n k) P.i x).card:ℝ) by positivity)
      change J*P.testU n k x ≤ _ at e
      dsimp only [d,delta,A,f] <;> linarith
    refine le_trans ?_ (sum_le_sum (fun k _=>he k))
    rw [← sum_mul]
    change 1/4<P.probed n T x at hz
    nlinarith
  have hv :
    ((P.active n).card:ℝ)*d ≤ (U0.card:ℝ)*(T+1:ℝ)^2 := by
    calc
      _ = ∑ x∈P.active n,d := by simp
      _ ≤ ∑ x∈P.active n,∑ k∈range T,((rowlo P.S (P.testG n k) P.i x).card:ℝ)*(delta*P.f) :=
          sum_le_sum H
      _ ≤ ∑ x∈P.S,∑ k∈range T,((rowlo P.S (P.testG n k) P.i x).card:ℝ)*(delta*P.f) := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
          intro i _ _
          apply sum_nonneg; intro k _
          have he:0<P.f:=rate_pos _
          unfold delta A; positivity
      _ ≤ _ := by
          rw [sum_comm]
          refine le_trans (sum_le_sum (fun k (_:k∈range T)=>mark_sum P n h k)) ?_
          have hs := sum_le_sum (f:=fun k:ℕ=> (U0.card:ℝ)*((k:ℝ)+1))
                        (g:=fun _=>(U0.card:ℝ)*(T+1:ℝ))
                        (fun k (hk:k∈range T)=> by
                             have hv : (k:ℝ)≤T := Nat.cast_le.mpr (le_of_lt (mem_range.mp hk))
                             gcongr)
          simp only [sum_const,nsmul_eq_mul,card_range] at hs
          refine hs.trans ?_
          nlinarith [show (0:ℝ)≤U0.card by positivity]
  suffices ((P.active n).card:ℝ)*P.p.M ≤ (nodes P.S P.C).card by exact_mod_cast this
  have he := P.p.jOK
  have h' : P.p.M*((T:ℝ)+1)^2 ≤ d := by dsimp only [d,J,T]; unfold delta A at he ⊢; nlinarith
  have hz := mul_le_mul_of_nonneg_left h'
       (show (0:ℝ)≤ (P.active n).card by positivity)
  apply le_of_mul_le_mul_right _ (show 0<((T:ℝ)+1)^2 by positivity)
  linarith

end Stg
end Hie
end
end ExactDerandomization

end

section

namespace ExactDerandomization.Hie
noncomputable section
open Analysis Finset

lemma fromrad (M x i) (h:i < M) :
    radix M x i / M=x ∧ radix M x i % M=i := by
  simp [radix,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,Nat.add_mul_div_left i x (show 0<M by omega)]
lemma inside {M x j : ℕ} {S : Domain} (h:x∈S) (e:j<M) : radix M x j∈copyZone M S :=
    mem_image.2 ⟨(x,j),mem_product.2 ⟨h,mem_range.2 e⟩,rfl⟩
lemma repr_copy {M x} {S:Domain} (h:x∈copyZone M S) :
    ∃ y∈S,∃ j<M, x=radix M y j := by
  obtain ⟨⟨y,j⟩,e,rfl⟩:=mem_image.1 h
  exact ⟨y,(mem_product.1 e).1,j,mem_range.1 (mem_product.1 e).2,rfl⟩
lemma member_copy {M x} {S:Domain} (h:0<M) :
    x∈copyZone M S ↔ x/M∈S := by
  constructor
  · intro h; obtain ⟨y,e,j,k,rfl⟩:=repr_copy h; rwa [(fromrad M y j k).1]
  intro he
  simpa [radix,Nat.mod_add_div] using inside he (Nat.mod_lt x h)
lemma eval_copies {M S} (f : Vec) :
    ∑ x∈copyZone M S,f x = ∑ x∈S,∑ i∈range M,f (radix M x i) := by
  rw [copyZone,sum_image]; exact sum_product ..
  intro a ha b hb e
  have h1:=fromrad M a.1 a.2 (mem_range.1 (mem_product.1 ha).2)
  have h2:=fromrad M b.1 b.2 (mem_range.1 (mem_product.1 hb).2)
  change radix M a.1 a.2 = radix M b.1 b.2 at e; rw [e] at h1; grind

lemma share_nn (M i) (t) : 0 ≤ share M i t := by
  have he : in01 (slice t) := rising_mem _ _ _
  unfold share in01 at *
  obtain ⟨he,h⟩:=he
  split
  · exact add_nonneg (by linarith) (by positivity)
  · positivity

lemma share_sum (M) (h:0<M) (t) : ∑ j∈range M,share M j t = 1 := by
  simp only [share,sum_add_distrib,sum_const,nsmul_eq_mul,card_range]
  simp [h]
  field_simp
  linarith

lemma share_le {M i} (he:i<M) (t) : share M i t≤1 := by
  rw [← share_sum M (by omega) t]
  exact single_le_sum (fun i _=>share_nn M i t) (mem_range.2 he)

namespace Stg
variable (P : Stg) (n : ℕ) [Fact n.Prime]

lemma mpos : 0 < P.p.M := by have := P.p.mOK; omega
lemma fac_mem (x i) : in01 (P.fac n x i) := by
  unfold fac; split; norm_num [in01]
  exact rising_mem _ _ _

lemma edge_w (x y) {i} (h:i<P.p.M) :
    P.newMat n x (radix P.p.M y i) =
       P.fac n (x/P.p.M) (x%P.p.M)*P.D n (x/P.p.M) y *
                      share P.p.M i (P.D n (x/P.p.M) y/P.f) := by
  dsimp only [newMat];  rw [(fromrad _ y _ h).1,(fromrad _ y _ h).2]

lemma edge_small (h : Step P.S P.f P.C) (x y) :
    P.newMat n x y ≤ rate (P.i+1) := by
  let f := P.fac n (x/P.p.M) (x%P.p.M)
  let d := P.D n (x/P.p.M) (y/P.p.M)
  let s := share P.p.M (y%P.p.M) (d/P.f)
  have hb : rate (P.i+1)=P.f/16 := by unfold Stg.f rate; rw [pow_succ]; ring
  rw [hb]; change f*d*s≤_
  have hD:=P.dbounds n h
  have hp : 0≤d:= hD.nn ..
  have hm : 0 ≤ s:=share_nn ..
  have hf : f≤1:=(P.fac_mem ..).2
  have he := mul_le_mul_of_nonneg_right (show f*d≤d by nlinarith) hm
  refine le_trans he ?_
  have hz : 0<P.f:=rate_pos _
  rcases le_total bound1 (d/P.f) with e|e
  · have hw : s=(P.p.M:ℝ)⁻¹ := by
      dsimp only [s,share,slice]
      rw [rising_top (by norm_num) e]; split <;> simp
    have hd : d ≤ (P.p.T+1:ℝ)*P.f := by
      simpa only [Nat.cast_add,Nat.cast_one,one_mul] using hD.key (x/P.p.M) (y/P.p.M)
    rw [hw,← div_eq_mul_inv]
    have h' : 16*(P.p.T+1:ℝ) < P.p.M := by exact_mod_cast P.p.mOK
    apply (div_le_iff₀ (show 0<(P.p.M:ℝ) by linarith)).2
    nlinarith
  · have hs : s≤1 := share_le (Nat.mod_lt _ P.mpos) _
    have he:= (div_le_iff₀ hz).1 e
    unfold bound1 at he; nlinarith

lemma newGood (h : Step P.S P.f P.C) :
    Step (P.next n).S (P.next n).f (P.next n).C := by
  have he := P.dbounds n (S':=P.S) h
  constructor
  · intro x y
    exact mul_nonneg (mul_nonneg (P.fac_mem ..).1 (he.nn ..)) (share_nn ..)
  · intro x y; rw [one_mul]; exact P.edge_small n h x y
  · intro x
    have H (y : ℕ) : ∑ j∈range P.p.M, P.newMat n x (radix P.p.M y j) =
        P.fac n (x/P.p.M) (x%P.p.M)*P.D n (x/P.p.M) y := by
      let a := P.fac n (x/P.p.M) (x%P.p.M)
      let t := P.D n (x/P.p.M) y
      refine Eq.trans (b:=∑ j∈range P.p.M,a*t*share P.p.M j (t/P.f)) (sum_congr rfl ?_) ?_
      · intro i hi; exact P.edge_w n _ _ (mem_range.1 hi)
      · rw [← mul_sum,share_sum _ P.mpos, mul_one]
    change ∑ y∈copyZone P.p.M P.S,P.newMat n x y≤1
    rw [eval_copies]
    simp only [H,← mul_sum]
    exact (mul_le_mul (P.fac_mem ..).2 (he.row _) (sum_nonneg (fun _ _=>he.nn ..))
            (by norm_num)).trans_eq (one_mul _)
  · intro x y hi
    let M:=P.p.M
    have ha : 0<P.D n (x/M) (y/M) := by
      have ht := he.nn (x/M) (y/M)
      by_contra! hc
      change 0 < _*P.D n (x/M) (y/M)*_ at hi
      rw [le_antisymm hc ht] at hi; simp at hi
    obtain ⟨ha,hb,hc⟩:=he.loc _ _ ha
    refine ⟨(member_copy P.mpos).2 ha, (member_copy P.mpos).2 hb,?_⟩
    by_contra! H
    exact (not_lt_of_ge (Nat.div_le_div_right H)) hc

lemma nonprimary (h : Step P.S P.f P.C) (x y j) (hj:j≠0)
    (ht : share P.p.M j (P.D n x y/P.f)≠0) :
    1/2 < P.probed n P.p.T y ∧ P.fac n y j=1 := by
  have hp : 1/2 < P.probed n P.p.T y := by
    by_contra! e
    have hu := good_col h (rate_pos _) (fun x => (show in01 (P.gm n P.p.T x) from gamma_mem _)) P.p.tOK x y (gamma_full e)
    change P.D n x y≤_ at hu
    apply ht
    dsimp [share,slice]
    rw [rising_bot (by norm_num)
          ((div_le_iff₀ (rate_pos P.i)).mpr (le_trans hu (by
             change good*rate P.i ≤ bound0*rate P.i; exact mul_le_mul_of_nonneg_right (by norm_num [good,bound0]) (le_of_lt (rate_pos _))))),ite_eq_right hj]
    simp
  refine ⟨hp,?_⟩; unfold fac boost; rw [ite_eq_right hj,rising_top (by norm_num) hp.le]

lemma commute (h : Step P.S P.f P.C) (v : Vec) (x) :
    mv (P.next n).S (P.next n).C (P.project n v) x =
        P.project n (mv P.S (P.D n) v) x := by
   let M:=P.p.M
   let a:=P.fac n (x/M) (x%M)
   have e (y) : ∑ j∈range M, P.newMat n x (radix M y j)*P.project n v (radix M y j)
                  =a*(P.D n (x/M) y * v y) := by
     let D:=P.D n (x/M) y
     let f (j) := share M j (D/P.f)
     refine Eq.trans (b:=∑ j∈range M,(a*(D*v y))*f j) (sum_congr rfl ?_) ?_
     · intro i hi
       have ht : i<P.p.M:=mem_range.1 hi
       rw [P.edge_w n _ _ ht]
       unfold project; dsimp only
       rw [(fromrad _ _ _ ht).1,(fromrad _ _ _ ht).2]
       change a*D*f i* (P.fac n y i * v y)=_
       by_cases he:f i=0
       · simp [he]
       have hp : P.fac n y i=1 := by
         by_cases hs:i=0
         · simp [fac,hs]
         exact (P.nonprimary n h (x/M) y i hs he).2
       rw [hp]; ring
     · rw [← mul_sum, show ∑ j ∈ range M,f j=1 from share_sum M P.mpos _,mul_one]
   change ∑ y∈copyZone M P.S,_=a*_
   rw [eval_copies]; change ∑ y∈P.S,_=a*∑ y∈P.S,_
   rw [mul_sum]; exact sum_congr rfl fun i _=> e i

lemma few_nodes (h : Step P.S P.f P.C) (hl: 2^P.i ≤ n) :
    (nodes (P.next n).S (P.next n).C).card ≤ 2*(nodes P.S P.C).card := by
   let M:=P.p.M
   let T:=nodes P.S P.C
   let E:=P.active n
   let A':=T.image (fun i=>radix M i 0)
   have he:= P.dbounds n (restrict h (subset_refl T))
   have hz (i j) (hi:0<P.newMat n i j) :
         0 < P.D n (i/M) (j/M) ∧
          P.fac n (i/M) (i%M)≠0 ∧ share M (j%M) (P.D n (i/M) (j/M)/P.f)≠0 := by
      let x:=P.fac n (i/M) (i%M)
      let y:=P.D n (i/M) (j/M)
      let z:=share M (j%M) (y/P.f)
      change 0<x*y*z at hi
      change 0<y ∧ x≠0 ∧ z≠0
      have hh : 0≤ y:=he.nn (i/M) (j/M)
      have : x*y*z≠0 := ne_of_gt hi
      simp only [ne_eq,mul_eq_zero,not_or] at this
      exact ⟨lt_of_le_of_ne hh (Ne.symm this.1.2), this.1.1,this.2⟩
   have hh : nodes (P.next n).S (P.next n).C ⊆ A' ∪ copyZone M E := by
     intro i hi
     obtain ⟨e,y,hy,h'⟩:= mem_filter.mp hi
     have hk := (member_copy P.mpos).1 e
     have hu : radix M (i/M) (i%M)=i := Nat.mod_add_div i M
     rcases h' with hp|hp
     · obtain ⟨h1,h2,-⟩:=hz i y hp
       by_cases hs:i%M=0
       · exact mem_union_left _ (mem_image.mpr ⟨_,(he.loc _ _ h1).1,(hs ▸ hu)⟩)
       · refine mem_union_right _ ((member_copy P.mpos).mpr (mem_filter.2 ⟨hk,?_⟩))
         by_contra! en
         exact h2 (by unfold fac boost; rw [ite_eq_right hs]; exact rising_bot (by norm_num) en)
     · obtain ⟨h1,-,h2⟩:=hz y i hp
       by_cases hs:i%M=0
       · exact mem_union_left _ (mem_image.mpr ⟨_,(he.loc _ _ h1).2.1,(hs ▸ hu)⟩)
       · have ht := (P.nonprimary n h (y/M) (i/M) (i%M) hs h2).1
         exact mem_union_right _ ((member_copy P.mpos).mpr (mem_filter.2 ⟨hk,
           lt_trans (by norm_num) ht⟩))
   have H := P.rare n h hl
   change E.card*M≤T.card at H
   calc _ ≤ _ := card_le_card hh
        _ ≤ _ := card_union_le _ _
        _ ≤ T.card + T.card := add_le_add card_image_le (le_trans card_image_le (by simpa using H))
        _ = _ := by dsimp [T]; omega

end Stg
end
end ExactDerandomization.Hie

end

section

namespace ExactDerandomization.Hie
noncomputable section
open Analysis Finset

lemma apply_add (S:Domain) (C:Mat) (f g : Vec) : mv S C (f+g)=mv S C f+mv S C g := by
  ext; simp [mv,mul_add,sum_add_distrib]
lemma add_apply (S:Domain) (C D:Mat) (f : Vec) : mv S (C+D) f=mv S C f+mv S D f := by
  ext; simp [mv,add_mul,sum_add_distrib]
lemma sub_apply (S:Domain) (C D:Mat) (f : Vec) : mv S (C-D) f=mv S C f-mv S D f := by
  ext; simp [mv,sub_mul,sum_sub_distrib]

namespace Prize

variable (n : ℕ) [Fact n.Prime]

lemma Correct.win {H : Prize} (h: H.Correct) (x : ℕ) : in01 (H.W x) := by
  have he := congrFun h.eq x
  have hu : 0 ≤ mv H.P.S H.P.C H.v x := sum_nonneg fun i _=>
     mul_nonneg (h.step.nn _ _) (h.v01 i).1
  obtain ⟨_,hh⟩:=h.v01 x
  exact ⟨h.Wnn x,by simp only [Pi.add_apply] at he <;> linarith⟩

lemma Correct.raise {H : Prize} (h: H.Correct) : (plus n H).Correct := by
  let P:=H.P
  let T:=P.S
  let F:=P.corr n P.p.T
  have he:=P.cbounds n h.step P.p.T
  constructor
  · exact P.newGood n h.step
  · intro x
    have ht: 0≤ (H.W+mv T F H.W) := fun i=> add_nonneg (h.Wnn i)
       (sum_nonneg fun j _=> mul_nonneg (he.nn i j) (h.Wnn j))
    exact mul_nonneg (P.fac_mem n _ _).1 (ht _)
  · intro i
    let x:=i/P.p.M
    change in01 (_*H.v _)
    exact ⟨mul_nonneg (P.fac_mem n x _).1 (h.v01 x).1,
     le_trans (mul_le_mul (P.fac_mem n x _).2 (h.v01 x).2 (h.v01 x).1 zero_le_one)
       (le_of_eq (one_mul _))⟩
  · ext x
    let W' := H.W+mv T F H.W
    change P.project n H.v x=P.project n W' x + _
    have e := P.commute n h.step H.v x
    change _=P.project n W' x+ mv (P.next n).S (P.next n).C (P.project n H.v) x
    rw [e]; unfold Stg.project; simp only []; rw [← mul_add]
    have heq : H.v=W'+mv T (P.D n) H.v := by
      change _=_+mv T ((P.C+mm T F P.C)-F) _
      rw [sub_apply,add_apply,mm_mv]
      have hf : mv T F H.v=mv T F H.W+mv T F (mv T P.C H.v) :=
         Eq.trans (congrArg (mv T F) h.eq) (apply_add T F ..)
      rw [hf]
      calc H.v = _ := h.eq
           _ = _ := by dsimp only [W',T,P,F]; abel
    have hu := congrFun heq (x/H.P.p.M)
    rw [show W' (x/P.p.M)+_ = H.v (x/P.p.M) from hu.symm]

lemma all {H : Prize} (h:H.Correct) (k) : (H.iterate n k).Correct := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact ih.raise n

lemma par (H : Prize) (k) : (H.iterate n k).P.p=H.P.p := by
  induction k with
  | zero=>rfl
  | succ k ih=>exact ih

lemma index (H : Prize) (k) : (H.iterate n k).P.i=H.P.i+k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change _ + 1=_
    rw [ih]
    omega

lemma unchanged (H : Prize) (k x) :
     (H.iterate n k).v (child H x k)=H.v x := by
   induction k with
   | zero=>rfl
   | succ k ih=>
     simp only [child,iterate,plus,Stg.project,par]
     have he := fromrad _ (child H x k) 0 H.P.mpos
     simp only [he.1,he.2,Stg.fac,ite_true, if_true,one_mul]; exact ih

lemma reach (H : Prize) (k) {x} (hx:x∈H.P.S) :
     child H x k ∈ (H.iterate n k).P.S := by
   induction k with
   | zero=>exact hx
   | succ k ih=>
     have he := inside ih H.P.mpos
     simp only [child,iterate,plus,Stg.next,par]; exact he

lemma density {H : Prize} (h:H.Correct) (k) (hl : 2^(H.P.i+k)≤n) :
    (nodes (H.iterate n k).P.S (H.iterate n k).P.C).card ≤ H.P.S.card*2^k := by
  induction k with
  | zero=> simpa only [iterate,nodes,pow_zero,mul_one] using card_le_card
                    (filter_subset (s:=H.P.S) _)
  | succ k ih=>
    have hk : 2^(H.P.i+k)≤n:=le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hl
    let P:=(H.iterate n k).P
    calc _ ≤ 2*(nodes P.S P.C).card :=
           P.few_nodes n ((all n h k).step) (by simp only [P,index]; exact hk)
         _ ≤ _ := by
           rw [pow_succ]
           have he : (nodes P.S P.C).card≤_:=ih hk
           rw [← mul_assoc]; omega

lemma finish {H : Prize} (h:H.Correct) (k) (hl : 2^(H.P.i+k) ≤ n) (x) :
    0 ≤ H.v x-(H.iterate n k).W (child H x k) ∧
    H.v x-(H.iterate n k).W (child H x k) ≤
       ((H.P.S.card * 2^k : ℕ) : ℝ) * rate (H.P.i+k) := by
  let P:=H.iterate n k
  let T:=P.P
  let y:=child H x k
  rw [← unchanged n H k x]
  have hs : P.Correct:=all n h k
  have he : (P.v y)-P.W y = mv T.S T.C P.v y:= by
    have h:=congrFun hs.eq y; dsimp only [Pi.add_apply] at h; rw [h]; ring
  change 0≤ P.v y-P.W y ∧ P.v y-P.W y≤_
  rw [he]
  have hu (i) := mul_nonneg (hs.step.nn y i) (hs.v01 i).1
  refine ⟨sum_nonneg fun i _=>hu i,?_⟩
  let S:=nodes T.S T.C
  have hp:S ⊆ T.S := filter_subset ..
  have hh := restrict hs.step (subset_refl S)
  unfold mv
  rw [← sum_subset hp]
  · have hf : T.f=rate (H.P.i+k) := by simp only [Stg.f,T,P,index]
    calc
     _ ≤ ∑ _i∈S,T.f := sum_le_sum fun i _=> (mul_le_mul (hh.key ..) (hs.v01 i).2
                (hs.v01 i).1 (by unfold Stg.f; have := rate_pos T.i; positivity)).trans_eq (by ring)
     _ ≤ _ := by
       simp only [sum_const,nsmul_eq_mul,hf]
       exact mul_le_mul_of_nonneg_right (by exact_mod_cast density n h k hl) (le_of_lt (rate_pos _))
  · intro i hi hk
    have hu : ¬0<T.C y i := fun h=> hk (hh.loc y i h).2.1
    rw [le_antisymm (le_of_not_gt hu) (hs.step.nn ..),zero_mul]

end Prize
end
end ExactDerandomization.Hie

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ProbabilityAtoms
attribute [-instance] _root_.OAI.ExactDerandomization.Est.Spray.instDecidableBusy
attribute [-simp] _root_.OAI.ExactDerandomization.Aurora.Folk.lowF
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

namespace ExactDerandomization.Analysis
noncomputable section

lemma clip_ic (a b) : Ic 1 (clip a b) := by intro x y e; unfold clip; grind
lemma clip_lip (a b) : Lip 1 (clip a b) := (clip_ic a b).lip
lemma clip_bounds {a b} (h:a≤b) (x) : a≤ clip a b x ∧ clip a b x≤b := by unfold clip; grind
lemma sandwich {u a b:ℝ} (h:-u≤a) (e:b≤u) (x) :
    clip a b (sat u x)=clip a b x := by unfold sat clip; grind

lemma Lip.raise {a b f} (h : Lip a f) (e:a≤b) : Lip b f :=
   fun x y=> le_trans (h x y) (mul_le_mul_of_nonneg_right e (abs_nonneg _))

lemma Lip.chain {a b f g} (h : Lip a f) (e : Lip b g) (ha:0≤a) :
    Lip (a*b) (fun x=>f (g x)) := by
  intro x y
  refine le_trans (h (g x) (g y)) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (e x y) ha

lemma Frag.raise {c f} (h : Frag c f) {b} (hb:c≤b) : Frag b f := by
  refine ⟨h.one.trans hb,h.nn,fun x=>(h.ub x).trans hb,h.lip.raise hb,fun x=>?_⟩
  calc f (sat b x) = _:= (h.flat _).symm
       _ = f (sat c x) := by
            unfold sat
            rw [show clip (-c) c (clip (-b) b x)=clip (-c) c x from sandwich (by linarith) hb x]
       _ = _:=h.flat x

lemma Frag.lipprod {c d : ℝ} {f g p q : ℝ}
    (he:|f| ≤ c) (hg:|q|≤d) :
    |f*p-g*q| ≤ c * |p-q| + d  * |f-g| := by
  have hv : f*p-g*q=f*(p-q)+q*(f-g) := by ring
  rw [hv]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right he (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hg (abs_nonneg _))

lemma Frag.mul {c d f g} (h:Frag c f) (e:Frag d g) :
    Frag (2*c*d) (fun x=> f x*g x) := by
  have hc:=h.one; have hd:=e.one
  have hk x : fourth (f x*g x)=fourth (f x)*fourth (g x) :=
     fourth_mul (h.nn x)
  have hs (b : ℝ) (ht:1≤b): 0≤b := by linarith
  refine ⟨by nlinarith,fun x=>mul_nonneg (h.nn _) (e.nn _),fun x=>?_,fun x y=>?_,fun x=>?_⟩
  · rw [hk]
    have ht := mul_le_mul (h.ub x) (e.ub x) (fourth_nn _) (hs c hc)
    nlinarith
  · simp only [hk]
    have he (x : ℝ) : |fourth x|=fourth x := abs_of_nonneg (fourth_nn _)
    refine (Frag.lipprod (c:=c) (d:=d) (by rw [he];apply h.ub)
         (by rw [he]; apply e.ub)).trans ?_
    have ht := mul_le_mul_of_nonneg_left (h.lip x y) (hs d hd)
    have hy := mul_le_mul_of_nonneg_left (e.lip x y) (hs c hc)
    dsimp only at ht hy
    linarith
  · have hx := (h.raise (b:=2*c*d) (by nlinarith)).flat x
    have he := (e.raise (b:=2*c*d) (by nlinarith)).flat x
    simp only [hx,he]

lemma Frag.scale_clip {c f} (h:Frag c f) {u d a b:ℝ} (hu:|u|≤d) :
    Frag (c*d + |a| + |b| + c) (fun x=> f (u*clip a b x)) := by
  let z:=c*d+|a|+|b|+c
  have hc := h.one; have hd:=abs_nonneg u; have he:=abs_nonneg a; have ht:=abs_nonneg b
  have hv : c≤z := by dsimp only [z] <;> nlinarith
  refine ⟨h.one.trans hv,fun _=>h.nn _,fun x=> le_trans (h.ub _) hv,fun x y=>?_,fun x=>?_⟩
  · have hh : |u * clip a b y-u*clip a b x|≤d * |y-x| := by
      rw [← mul_sub,abs_mul]
      have h := clip_lip a b x y
      rw [one_mul] at h
      exact mul_le_mul hu h (abs_nonneg _) (le_trans hd hu)
    have hz := mul_le_mul_of_nonneg_left hh (show 0 ≤ c by linarith)
    dsimp only [z]
    calc _ ≤ _ := h.lip (u*clip a b x) (u*clip a b y)
         _ ≤ _ := by nlinarith [abs_nonneg (y-x)]
  · rw [sandwich]
    · nlinarith [neg_le_abs a]
    · nlinarith [le_abs_self b]

lemma Frag.cnst (x : ℝ) (h:0≤x) : Frag (1+fourth x) (fun _=>x) :=
   ⟨by linarith [fourth_nn x],fun _=>h,fun _=>by linarith,by
     intro a b; simp; have := fourth_nn x; positivity,fun _=>rfl⟩

/-- convenient sufficient condition for bounded-away-from-zero leaves -/
lemma rootSlope {z x y : ℝ} (h:0<z) (hx:z≤x) (hy:z≤y) :
    |fourth y-fourth x| ≤ |y-x|/(fourth z)^3 := by
  have hu (a b : ℝ) (ha:z≤a) (hab:a≤b) :
       |fourth b-fourth a| ≤ |b-a|/(fourth z)^3 := by
    let r:= fourth z; let s:=fourth a; let t:=fourth b
    have hr : 0 < r:=fourth_pos h
    have hs : r ≤ s:= fourth_mono ha
    have ht : s≤t:= fourth_mono hab
    change |t-s| ≤ |b-a|/r^3
    rw [abs_of_nonneg (sub_nonneg.mpr ht), abs_of_nonneg (sub_nonneg.mpr hab),
       le_div_iff₀ (pow_pos hr _)]
    have hj : r^3≤t^3+t^2*s+t*s^2+s^3 := by
      have hv : r^3 ≤ s^3 := pow_le_pow_left₀ (le_of_lt hr) hs 3
      have h1:0 < s := lt_of_lt_of_le hr hs; have h2:0<t:=lt_of_lt_of_le h1 ht
      exact le_trans hv (le_add_of_nonneg_left (by positivity))
    have he : s^4=a:=fourth_four (by linarith)
    have hg : t^4=b:=fourth_four (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr ht)]
  rcases le_total x y with h|h
  · exact hu x y hx h
  · rw [abs_sub_comm,abs_sub_comm y x]
    exact hu y x hy h

lemma frag_positive {low high u c : ℝ} {f : ℝ→ℝ} (h:0<low)
   (_:0≤u) (e : ∀ x, low ≤ f x ∧ f x≤high)
   (he : Lip c f) (hh : ∀ x,f (sat u x)=f x) :
    ∃ c', Frag c' f := by
  let C := max (max u 1) (max (fourth high) (c/(fourth low)^3))
  have hs : 1≤C ∧ u≤C ∧ fourth high≤C ∧ c/(fourth low)^3≤C := by unfold C; grind
  refine ⟨C,hs.1,fun x=> le_trans (le_of_lt h) (e x).1,fun x=>
          le_trans (fourth_mono (e x).2) hs.2.2.1, ?_,fun x=>?_⟩
  · refine Lip.raise (a:=c/(fourth low)^3) ?_ hs.2.2.2
    intro x y
    have hy := rootSlope h (e x).1 (e y).1
    exact hy.trans (by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (he x y) (pow_nonneg (fourth_nn _) _ ))
  · have hee : sat u (sat C x)=sat u x := sandwich (by linarith [hs.2.1]) hs.2.1 x
    calc _ = f (sat u (sat C x)) := (hh _).symm
         _ = _ := by rw [hee,hh]

lemma frag_switch {a b : ℝ} (h:a<b) :
    ∃ c, Frag c (rising a b) ∧ Frag c (fun x=>1-rising a b x) := by
  obtain ⟨v,hv,hr,hn⟩ := rising_root h
  let c:=max (max (-a) b) (max 1 v)
  have hh : -a ≤ c ∧ b ≤ c ∧ 1 ≤ c ∧ v ≤ c := by unfold c; grind
  have h0 {x:ℝ} (hx:x≤1) : fourth x ≤ c := by
    exact (fourth_mono hx).trans (by simpa [fourth] using hh.2.2.1)
  have hf (x) : rising a b (sat c x)=rising a b x := by
    unfold sat clip
    rcases le_total x (-c) with hl|hl
    · rw [rising_bot h (by grind),rising_bot h (by linarith [hh.1])]
    rcases le_total c x with he|he
    · rw [rising_top h (by grind),rising_top h (by grind)]
    rw [max_eq_right hl,min_eq_right he]
  refine ⟨c,⟨hh.2.2.1,fun _=>(rising_mem ..).1,fun _=> h0 (rising_mem ..).2,
        hr.raise hh.2.2.2,hf⟩,hh.2.2.1,fun x=>?_,fun x=>?_,hn.raise hh.2.2.2,fun x=>?_⟩
  · exact sub_nonneg.mpr (rising_mem ..).2
  · exact h0 (sub_le_self _ (rising_mem ..).1)
  · simp only [hf]

end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

lemma cut_low {x : ℝ} (h:x≤1/2) : cut x=0 := rising_bot (by norm_num) h

lemma sw_bot {x k} (h:x≤1/2) : sw k x=0 := by rw [sw,cut_low h]; ring
lemma rate0 : rate 0=1 := by norm_num [rate]
lemma cap_hi (P) : 16 ≤ cap P := by unfold cap; linarith

lemma tone_mem (P d) : 1/2 ≤ tone P d ∧ tone P d ≤ cap P :=
    clip_bounds (by linarith [cap_hi P]) d
lemma bfrag_low (P k l i) {d} (h:d≤1/2) :
    bfrag P k l i d=0 := by
  have e: tone P d=1/2:=by unfold tone clip; rw [max_eq_left h,min_eq_right (by linarith [cap_hi P])]
  rw [bfrag,e,sw_bot (le_refl _)]; ring

lemma dir_regular (P : Const) :
   ∃ c:ℝ, ∀ i, Frag c (dirShare P i) := by
  have hA : bound0<bound1 := by norm_num
  obtain ⟨c1,hc1,-⟩:= frag_switch hA
  have h0 : 0<P.M := by have := P.mOK; omega
  have hp : 0<(P.M:ℝ) := by exact_mod_cast h0
  let q:ℝ := (P.M:ℝ)⁻¹
  have he : 0<q := inv_pos.mpr hp
  have hm : 1≤ (P.M:ℝ):= by exact_mod_cast h0
  have hl : ∀ x, q ≤ share P.M 0 x ∧ share P.M 0 x ≤ 1 := by
    intro x
    refine ⟨?_,share_le h0 _⟩
    unfold share Hie.slice
    rw [ite_eq_left rfl, div_eq_mul_inv]
    obtain ⟨hv,hu⟩ := rising_mem bound0 bound1 x
    change q ≤ 1-_+_*q
    have hh:q ≤ 1 := by unfold q; rw [inv_le_one₀ hp]; exact hm
    nlinarith
  have hR := (rising_ic hA).lip
  let Z := 8/(bound1-bound0)
  obtain ⟨cr,hr⟩ := frag_positive (f:=share P.M 0) (c:=Z*(1+q)) (u:=c1) he
    (by linarith [hc1.one]) hl (by
      intro x y
      let g z := Hie.slice z
      change |(share ..)-(share ..)|≤_
      have hl : share P.M 0 y-share P.M 0 x = -(g y-g x)+(g y-g x)*q := by
        unfold share g q; simp only [ite_true, if_true,div_eq_mul_inv] <;> ring
      have h1 : |g y-g x|≤ Z * |y-x|:=hR x y
      rw [hl]
      refine (abs_add_le ..).trans ?_
      rw [abs_neg,abs_mul,abs_of_pos he]
      nlinarith [mul_le_mul_of_nonneg_right h1 he.le]) (by intro x; unfold share Hie.slice; rw [hc1.flat])
  let v := 2*c1*(1+fourth q)
  have hv (i : ℕ) (h:i≠0) : Frag v (share P.M i) := by
    unfold share
    simpa only [share,h,↓reduceIte,zero_add,div_eq_mul_inv,Hie.slice] using
               hc1.mul (Frag.cnst q (le_of_lt he))
  let b:=max cr (max v (1+fourth 1))
  refine ⟨b,fun i=>?_⟩
  cases i with
  | none=> exact (Frag.cnst 1 (by norm_num)).raise (by unfold b; grind)
  | some i=>
    rcases eq_or_ne i 0 with h|h
    · subst i; exact hr.raise (le_max_left ..)
    · exact (hv i h).raise (by unfold b; grind)

lemma bin_reg (P : Const) (R : ℝ) :
    ∃ c:ℝ, ∀ k l i, rate k/rate l≤R → Frag c (bfrag P k l i) := by
  let a:ℝ:=1/2
  let u:=cap P
  obtain ⟨cl,hl⟩ := frag_positive (f:=tone P) (c:=1) (u:=u)
          (show 0<a by norm_num [a]) (show 0≤u by linarith [cap_hi P]) (tone_mem P)
           (clip_lip a u) (fun x=>sandwich (show -u ≤ a by have:=cap_hi P; dsimp only [u,a] <;> linarith) le_rfl x)
  obtain ⟨cs,hchi,hbar⟩:=frag_switch (show a<1 by norm_num [a])
  obtain ⟨cr,hr⟩:=dir_regular P
  let K (c d:ℝ) := c*d+|a|+|u|+c
  have hu : Frag (K cs 1) (fun x=>cut (tone P x)) := by
    simpa only [K,one_mul,tone] using hchi.scale_clip
                      (a:=a) (b:=u) (d:=1) (show |(1:ℝ)|≤ 1 by norm_num)
  let v := max (K cs (1/16)) (1+fourth 1)
  have he k : Frag v (fun x=> highcut k (tone P x)) := by
    by_cases h:k=0
    · simp only [highcut,h, ↓reduceIte]
      exact (Frag.cnst 1 (by norm_num)).raise (le_max_right ..)
    · simp only [highcut,h, ↓reduceIte,cut]
      have H:=hbar.scale_clip (a:=a) (b:=u) (show |(1/16:ℝ)| ≤ 1/16 by norm_num)
      refine Frag.raise ?_ (le_max_left ..)
      convert H using 1
      all_goals try with_reducible_and_instances rfl
      ext x
      congr 2; change tone P x/16=1/16*tone P x; ring
  refine ⟨2*(2*cl*(2*K cs 1*v))*K cr R,fun k l i h=>?_⟩
  have hh := (hr i).scale_clip (a:=a) (b:=u) (d:=R) (show |rate k/rate l|≤R by
     rw [abs_of_pos (div_pos (rate_pos _) (rate_pos _))]
     exact h)
  exact (hl.mul (hu.mul (he k))).mul hh

lemma shoulder_reg (P : Const) : ∃ c:ℝ, Frag c (Qc P) := by
  obtain ⟨c,hc,h⟩ := shoulder_root A A (by norm_num [A])
  let b:=cap P
  let C:=max b (max c (fourth (Q b)))
  have H : 16≤b := cap_hi P
  have H' : b≤C ∧ c≤C ∧ fourth (Q b) ≤ C := by unfold C; grind
  refine ⟨C,by linarith [H'.1],fun x=> Qnn _,fun x=>?_,?_,?_⟩
  · refine le_trans (fourth_mono ?_) H'.2.2
    exact (Qic _ _ (clip_bounds (by linarith) _).2).1
  · exact (h.lip.chain (clip_lip 0 b) hc.le).raise (by rw [mul_one]; exact H'.2.1)
  · intro x; unfold Qc; rw [sandwich (by linarith [H'.1]) H'.1]

lemma Qc_low {P x} (h:x≤A) : Qc P x=0 := by
  exact shoulder_bot (by norm_num [A]) (show clip 0 (cap P) x ≤ A by
    unfold clip; have : (0:ℝ)≤A:=by norm_num [A]
    exact (min_le_right ..).trans (max_le this h))

end
end ExactDerandomization.At

end

section

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

lemma zp : 0 < zeta := by norm_num [zeta,small,delta,A]
lemma dp : 0 < delta := by norm_num [delta,A]

lemma within_den (x) : 1/2 ≤ den x ∧ den x ≤ 1 := by
  have hp:=zp
  have h:=clip_bounds (a:=zeta/2) (b:=zeta) (by linarith) x
  unfold den; constructor
  · rw [le_div_iff₀ hp]; linarith [h.1]
  · rw [div_le_iff₀ hp]; linarith [h.2]
lemma inv_den (x) : 1 ≤ divisor x ∧ divisor x ≤ 2 := by
  have h:=within_den x
  have hp : 0 < den x := by linarith [h.1]
  unfold divisor
  rw [inv_eq_one_div,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith [h.1,h.2]
lemma den_reg : ∃ c,Frag c divisor := by
  have hz:=zp
  refine frag_positive zero_lt_one hz.le inv_den (c:=4/zeta) ?_ ?_
  · intro x y
    let p:=den x
    let q:=den y
    have h : 1/2 ≤ p ∧ p ≤ 1 := within_den x
    have e : 1/2 ≤ q ∧ q ≤ 1 := within_den y
    have hp : 0<p := by linarith [h.1]
    have hq : 0<q := by linarith [e.1]
    change |q⁻¹-p⁻¹|≤ _
    rw [show q⁻¹-p⁻¹=(p-q)/(p*q) from by field_simp, abs_div,abs_of_pos (mul_pos hp hq)]
    have hg : |p-q| ≤ |y-x|/zeta := by
      unfold p q den; rw [← sub_div,abs_div,abs_of_pos hz]
      have h:=clip_lip (zeta/2) zeta x y
      rw [abs_sub_comm _ (clip _ _ y)]
      rw [one_mul] at h
      gcongr
    have ht : 1/4≤p*q := by nlinarith [e.1,h.1]
    rw [div_le_iff₀ (mul_pos hp hq)]
    refine le_trans hg ?_
    have hx:=abs_nonneg (y-x)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hz]; nlinarith
  · intro x
    unfold divisor den
    rw [sandwich (by linarith) le_rfl]

lemma TS.nn {z C f} (h : TS z C f) x r q : 0≤ f.eval x r q :=
  mul_nonneg (mul_nonneg (h.start.nn x) (h.row.nn r)) (h.quo.nn q)
lemma TS.base {z C f} (h : TS z C f) x r q :
    fourth (f.eval x r q)=fourth (f.start x)*fourth (f.row r)*fourth (f.quo q) := by
  unfold Trio.eval; rw [fourth_mul (mul_nonneg (h.start.nn x) (h.row.nn r)),
    fourth_mul (h.start.nn x)]
lemma TS.rootub {z C f} (h : TS z C f) x r q : fourth (f.eval x r q) ≤ C^3 := by
  rw [h.base]
  have hh:=h.row.one
  have he:=mul_le_mul (h.start.ub x) (h.row.ub r) (fourth_nn _) (by linarith)
  exact (mul_le_mul he (h.quo.ub q) (fourth_nn _) (by positivity)).trans_eq (by ring)

lemma TS.extend {f t c d} (h:TS t c f) (e:c≤d) : TS t d f :=
  ⟨h.start.raise e,h.row.raise e,h.quo.raise e,h.shut,h.off,h.full⟩

lemma main_ts {t C} (h : 0<t) :
    ∃ c, ∀ f, Frag C f → (∀ x ≤ t/2, f x=0) →
                      ∀ b, TS t c (mainT t f b) := by
  have hg : 0<eta t := div_pos h (by norm_num)
  obtain ⟨d,-,he⟩ := frag_switch (show eta t<2*eta t by linarith)
  obtain ⟨r,hr⟩:=den_reg
  have ht := Frag.cnst 1 zero_le_one
  let c:=max C (max d (max r (1+fourth 1)))
  refine ⟨c,fun f hh hp b=>⟨hh.raise (by unfold c; grind),he.raise (by unfold c; grind),
    ?_, fun x hx=>hp x (by linarith),fun x hx=> gate_shut h x ?_,gate_full h⟩⟩
  · cases b
    · exact ht.raise (by unfold c; grind)
    · exact hr.raise (by unfold c; grind)
  · unfold eta; linarith

lemma supp_ts0 {a b c d t : ℝ} (_ : 0<t) (ha:a<b) (hc:c<d)
    (hl : t/8 ≤ a) (hh:d ≤ t/40) (he:eta t ≤ c) :
    ∃ C, TS t C ⟨rising a b,fun x=>1-rising c d x,fun _=>1⟩ := by
  obtain ⟨s,h,-⟩:=frag_switch ha
  obtain ⟨r,-,e⟩:=frag_switch hc
  let C:=max s (max r (1+fourth 1))
  refine ⟨C,h.raise (by unfold C; grind),e.raise (by unfold C; grind),
    (Frag.cnst 1 zero_le_one).raise (by unfold C; grind),
    fun x h => rising_bot ha (le_trans h hl),
    fun x h=> ?_,fun x h=>?_⟩ <;> dsimp only
  · rw [rising_top hc (le_trans hh h)]; ring
  · rw [rising_bot hc (le_trans h he)]; ring

lemma supp_ts {t : ℝ} (h:0<t) :
    ∃ c,∀ b,TS t c (suppT t b) := by
  have hh : eta t≤ t/200 := by unfold eta; linarith
  obtain ⟨s,hs⟩:=supp_ts0 h (show t/8<t/6 by linarith)
             (show t/50<t/40 by linarith) le_rfl le_rfl (by linarith)
  obtain ⟨r,hr⟩:=supp_ts0 h (show t/4<t/3 by linarith)
             (show t/200<t/100 by linarith) (by linarith) (by linarith) hh
  exact ⟨max r s, fun b=>by cases b
                            · exact hr.extend (le_max_left ..)
                            · exact hs.extend (le_max_right ..)⟩

end
end ExactDerandomization.At

end

section

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

namespace Blob

lemma thin {S S' : Domain} {u : Blob} {K} {b c : ℝ} (h : S' ⊆ S) (hc : 0 ≤ c) (hb:c < b)
    (hi : ∀ i∈S', b ≤ (u.ts i).1 ∧ u.rk S K ≤ c) :
    S'.card ≤ K := by
  by_contra! he
  obtain ⟨i,hh⟩ := card_pos.mp (lt_of_le_of_lt K.zero_le he)
  let v:=fun i=>(u.ts i).1
  have ht : S' ⊆ S.filter (fun i=> b ≤ v i) :=
     fun j hk=>mem_filter.2 ⟨h hk,(hi j hk).1⟩
  have hs := (@rank_ge _ S v K b (lt_of_le_of_lt hc hb)).mpr
                        (lt_of_lt_of_le he (card_le_card ht))
  exact (not_le_of_gt hb) (le_trans hs (le_trans (le_max_left ..) (hi i hh).2))

lemma support_size {f : Trio} {t C} (h : TS t C f) (e:0<t)
     (u : Blob) (S : Domain) (K : ℕ) :
    (S.filter (fun i=>u.val S K f i≠0)).card ≤ K := by
  apply thin (u:=u) (b:=t/8) (c:=t/40) (filter_subset ..) (by linarith) (by linarith)
  intro i hk; have he: f.eval _ (u.rk S K) (u.ts i).2≠0:= (mem_filter.mp hk).2
  constructor
  · by_contra! hs; apply he
    unfold Trio.eval; rw [h.shut _ (le_of_lt hs)]; ring
  · by_contra! hs; apply he
    unfold Trio.eval; rw [h.off _ (le_of_lt hs)]; ring

end Blob
end
end ExactDerandomization.At

end

section

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

lemma clim_bound (p : Const) : (1+32*limitJ p.J)*128 ≤ (clim p+1:ℝ) := by
  unfold limitJ clim; push_cast <;> linarith

lemma shutoff_mem (x) : in01 (shutoff x) := by
  obtain ⟨h,e⟩:=rising_mem (1/4) (1/2) x
  unfold shutoff in01; constructor <;> linarith
lemma shutoff_full {x} (h:x≤1/4) : shutoff x=1 := by
  unfold shutoff; rw [rising_bot (by norm_num) h]; norm_num

namespace Grid

variable (t : Grid) (g : ℕ → Blob)

lemma incG_bounds (y) : in01 (t.incG g y) := by
  unfold incG; split
  · apply shutoff_mem
  · unfold in01; norm_num

lemma pre_support {C f b} (_:TS t.z C f) (_ : 0<t.z) (x y)
    (hh:t.pre g f b x y≠0) : x∈t.src ∧ y∈t.dst := by
  unfold pre at hh; split at hh
  · next e=> exact ⟨e.1,e.2.1⟩
  exact (hh rfl).elim
lemma pre_count {C f b} (h:TS t.z C f) (he : 0<t.z) (x) (A : Domain) :
    (A.filter fun i=> t.pre g f b x i≠0).card≤t.p.K := by
  refine le_trans (card_le_card ?_) (Blob.support_size h he (g x) t.dst t.p.K)
  intro i hi; have hk:= (mem_filter.1 hi).2
  unfold pre at hk; split at hk
  · next e=> exact mem_filter.2 ⟨e.2.1,hk⟩
  exact (hk rfl).elim

end Grid
end
end ExactDerandomization.At

end

section

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

namespace Ask
variable (q : Ask)
variable {n : ℕ} [Fact n.Prime]

lemma hth (x) (s) (t : Channel n) :
    gate q.z ((q.raw x s).rk (retain q.a q.S t) q.p.K)= throttle q.S q.G q.a q.p.K x t q.z := by
    rw [Blob.rk,max_eq_left]; rfl; exact rank_nn _ _ _

lemma gate1 (s t : Channel n) (y) :
    (q.hand s t).incG (q.rawplus t) y=(q.hand s t).incG q.botRow y := by
  have hs x : (q.hand s t).witness (q.rawplus t) false x y=
          (q.hand s t).witness q.botRow false x y := by
     unfold Grid.witness Grid.pre; split
     · simp [Trio.eval, Blob.val,suppT,rawplus,raw,botRow,Blob.rk]
     · rfl
  unfold Grid.incG Grid.rankin; simp_rw [hs]

lemma base_bath (s t : Channel n) (x y) (h:x∈(q.hand s t).src) (e:y∈(q.hand s t).dst) :
    q.bath s t x y=prep q.z (q.d x y)*throttle q.S q.G q.a q.p.K x t q.z *
                       (q.hand s t).incG q.botRow y := by
    simp only [bath,Grid.result,Grid.pre,h,e,true_or,true_and,ite_true, if_true,mul_one,
      Blob.val,Trio.eval,prepT, mainT,Bool.false_eq_true,ite_false, if_false]
    dsimp only [hand,botRow]
    rw [q.hth]; rfl

lemma bath_mem (s t : Channel n) (x y : ℕ) :
    in01 (q.bath s t x y) := by
  by_cases h : x∈(q.hand s t).src ∧ y∈(q.hand s t).dst
  · rw [q.base_bath s t x y h.1 h.2]
    have H (x y) (h:in01 x) (e:in01 y) : in01 (x*y) :=
       ⟨mul_nonneg h.1 e.1,(mul_le_mul h.2 e.2 e.1 zero_le_one).trans_eq (one_mul _)⟩
    exact H _ _ (H _ _ (rising_mem ..) (gate_mem ..)) ((q.hand s t).incG_bounds ..)
  · have e : q.bath s t x y=0 := by unfold bath Grid.result Grid.pre; split <;> grind
    rw [e]; unfold in01; norm_num

lemma tooth_mem (x y) : in01 (q.tooth n x y) :=
    expect_mem fun _=>expect_mem fun _=>q.bath_mem ..

lemma two_mono {x y : ℕ} {f g : Channel n → Channel n→ℝ}
    (h:∀ s t, hit q.u (x:ZMod n) s → hit q.t (y:ZMod n) t → f s t ≤ g s t) :
    q.two x y f≤q.two x y g :=
     av_mono fun _=>av_mono fun _=>h _ _ (hit_open ..) (hit_open ..)

lemma two_rw {x y : ℕ} {f g : Channel n→Channel n→ℝ}
    (h:∀ s t, hit q.u (x:ZMod n) s → hit q.t (y:ZMod n) t → f s t = g s t) :
    q.two x y f=q.two x y g :=
  le_antisymm (q.two_mono fun s t he hi=>le_of_eq (h s t he hi))
              (q.two_mono fun s t he hi=>le_of_eq (Eq.symm (h s t he hi)))

lemma valid_broad (s t : Channel n) (x y) (ht : q.a≤q.t)
    (hx:x∈q.S) (hy:y∈q.S)
    (h : hit q.u (x:ZMod n) s) (e : hit q.t (y:ZMod n) t) :
    x∈(q.hand s t).src ∧ y∈(q.hand s t).dst ∧ y∈(q.hand s t).narrow :=
    ⟨mem_filter.2 ⟨hx,h⟩,mem_filter.2 ⟨hy,contained q.t q.a ht e⟩,
      mem_filter.2 ⟨hy,e⟩⟩

lemma premask (s t : Channel n) (x y) (f : ℝ→ℝ) (col : Vec)
    (h : x∈(q.hand s t).src) (e : y∈(q.hand s t).dst) (ht : y∈(q.hand s t).narrow) :
    q.atomTrue f col s t x y = f (q.d x y)*throttle q.S q.G q.a q.p.K x t q.z *
       divisor (zeta*q.tooth n x y)*(q.hand s t).incG q.botRow y*col y := by
    simp only [atomTrue,Grid.result,q.gate1,Grid.pre,h,e,ht,or_true,true_and,ite_true, if_true,
        Blob.val, Trio.eval,mainT]
    rw [show (q.rawplus t x).ts y=(q.d x y,zeta*q.tooth n x y) from (by
       simp [rawplus,raw,show y∈retain q.t q.S t from ht])]
    have he := q.hth x (fun y=>if y∈retain q.t q.S t then zeta*q.tooth n x y else 0) t
    change gate _ ((q.rawplus t x).rk _ _) = _ at he
    dsimp only [hand]; rw [he]

lemma row_fail {col} (h : Valid q col n) {x y : ℕ} (hy:y∈q.S) :
    atP q.t (↑y:ZMod n) (cost q.S q.G q.a q.p.K x q.z) ≤ 1/128 := by
  have ht := q.p.KOK
  have he:=h.lo
  apply gate_bound (lt_of_lt_of_le dp h.lo) h.entry h.nonneg h.row h.adm (mem_range.1 (h.adm hy))
  refine le_trans ?_ ht
  have h1 : 0< eta q.z := by have := dp; unfold eta; linarith
  have h2 : 0<eta delta:=by norm_num [eta,A,delta]
  gcongr; unfold eta; apply div_le_div_of_nonneg_right he; norm_num

lemma col_fail {col} (h : Valid q col n) {x y : ℕ} (hx:x∈q.S) (hy:y∈q.S)
    (e : col y ≠ 0) (t : Channel n) :
    atP q.u (↑x:ZMod n) (fun s=>q.lbad s t y) ≤ 1/128 := by
   by_cases he:q.sp=true
   · obtain ⟨h1,h2,H⟩:=h.sparse he
     let W:=rowhi q.S q.G q.a y
     have hm : (W.card:ℝ)*rate q.a ≤ limitJ q.p.J := H y hy e
     have hs (s) :
        (clim q.p+1:ℝ)*q.lbad s t y ≤ tally q.u W s := by
        unfold lbad; split
        · rw [mul_zero]; unfold tally; positivity
        · next hbad=>
           rw [mul_one]
           let g:=q.hand s t
           let f i:=g.witness q.botRow false i y
           have hn : 1/4 < rank g.src f (clim q.p) := by
              by_contra! hc
              apply hbad
              simp only [Grid.incG,hand,he,ite_true, if_true]
              exact shutoff_full hc
           have hk := (rank_gt (by norm_num)).1 hn
           have hw : (g.src.filter fun i=> 1/4 < f i) ⊆ retain q.u W s := by
              intro i hi; obtain ⟨hi,hv⟩:=mem_filter.1 hi
              obtain ⟨hi',hi''⟩:=mem_filter.1 (show i ∈ retain q.u q.S s from hi)
              refine mem_filter.2 ⟨mem_filter.2 ⟨hi',?_⟩,hi''⟩
              by_contra! hle
              have hz : q.d i y < 2*delta := (div_lt_iff₀ (rate_pos q.a)).2 hle
              refine ne_of_gt (lt_trans (show 0<(1/4:ℝ) by norm_num) hv) ?_
              unfold f Grid.witness Grid.pre; split
              · simp only [Blob.val,botRow,raw,Trio.eval,suppT,g,hand,h1,Bool.false_eq_true,
                   ite_false, if_false]
                rw [rising_bot (by norm_num [A]) (show q.d i y≤A/4 from by
                    unfold delta A at *; linarith)]
                ring
              · rfl
           have hu : clim q.p<(retain q.u W s).card := lt_of_lt_of_le hk (card_le_card hw)
           unfold tally
           exact_mod_cast hu
     have hp := tally_cond (S:=W) (fun i hi=>h.adm (mem_filter.1 hi).1) h.src
                     (j:=q.u) x (mem_range.1 (h.adm hx))
     have hu :
        (clim q.p+1:ℝ)*atP q.u (↑x:ZMod n) (fun s=>q.lbad s t y) ≤
          atP q.u (↑x:ZMod n) (tally q.u W) := by
        unfold atP; rw [← av_cmul]; exact av_mono (fun _=> hs _)
     have ha : rate q.u ≤ rate q.a := by unfold rate; gcongr; norm_num
     have H := clim_bound q.p
     have hq : 1+W.card*(32:ℝ)*rate q.u≤1+32*limitJ q.p.J := by
        nlinarith [mul_le_mul_of_nonneg_left ha (show 0≤(W.card:ℝ) by positivity)]
     apply le_of_mul_le_mul_left _ (show 0 < (clim q.p+1:ℝ) by positivity)
     linarith
   · simp [atP,lbad,hand,Grid.incG,he,av_zero]

set_option maxHeartbeats 1000000 in
lemma normalized_mean {col} (h : Valid q col n) {x y : ℕ} (hx:x∈q.S) (hy:y∈q.S)
    {f : ℝ→ℝ} (hf : ∀ x ≤ q.z,f x=0) :
    q.two x y (n:=n) (fun s t=> q.atomTrue f col s t x y) = f (q.d x y)*col y := by
   let b (s t : Channel n) := throttle q.S q.G q.a q.p.K x t q.z*(q.hand s t).incG q.botRow y
   let w := q.tooth n x y
   let p:=q.two x y b
   have ht : q.two x y (n:=n) (fun s t=> q.atomTrue f col s t x y)
        = p*(f (q.d x y)*col y*divisor (zeta*w)) := by
     unfold p two atP; rw [← av_mulc]
     simp_rw [← av_mulc]
     apply congrArg av; ext s; apply congrArg av; ext t
     let i := openP q.u (↑x:ZMod n) s
     let j := openP q.t (↑y:ZMod n) t
     obtain ⟨a,a',a''⟩:= q.valid_broad i j x y h.tok hx hy (hit_open ..) (hit_open ..)
     change q.atomTrue f col i j x y=b i j*_
     rw [q.premask i j x y f col a a' a'']
     unfold b w; ring
   rw [ht]
   by_cases hg:f (q.d x y)=0
   · rw [hg]; ring
   by_cases he:col y=0
   · rw [he]; ring
   have hh:w=p := by
     have he' : prep q.z (q.d x y)=1 := by
       have H := lt_of_not_ge (show ¬ q.d x y ≤ q.z from fun h=>hg (hf _ h))
       have e:=lt_of_lt_of_le dp h.lo
       exact rising_top (by linarith) (by linarith)
     apply two_rw
     intro s t hk ht
     obtain ⟨a,a',-⟩:= q.valid_broad s t x y h.tok hx hy hk ht
     rw [q.base_bath s t x y a a',he',one_mul]
   have hu : 1/2 ≤ p := by
     let v (t : Channel n) := cost q.S q.G q.a q.p.K x q.z t
     have hm s t : 1-v t-q.lbad s t y ≤ b s t := by
       obtain ⟨a1,a2⟩:= (q.hand s t).incG_bounds q.botRow y
       let w:=throttle q.S q.G q.a q.p.K x t q.z
       obtain ⟨a3,a4⟩:= (show in01 w from gate_mem ..)
       have hw : 0≤b s t:=mul_nonneg a3 a1
       unfold lbad v cost
       split <;> split <;> simp_all [b] <;> linarith
     let u:=q.two x y (fun s t=>1-v t-q.lbad s t y)
     have hz:u≤p:=q.two_mono fun s t _ _=>hm s t
     have hrv:= q.row_fail h (x:=x) hy
     have hcv (t) := q.col_fail h hx hy he t
     have hh : 1/2≤u := by
        unfold u two atP
        rw [av_swap]
        simp only [av_sub,av_const]
        have hl :
            av (fun t:pc n q.t=> atP q.u (↑x:ZMod n)
                 (fun s=>q.lbad s (openP q.t (↑y:ZMod n) t) y)) ≤ 1/128 := by
           refine le_trans (b:=av (fun _ :pc n q.t=>1/128)) (av_mono fun i=>hcv _) ?_
           rw [av_const]
        dsimp only [atP] at hl hrv; unfold v
        linarith
     linarith
   have hz:= q.tooth_mem (n:=n) x y |>.2
   change w≤1 at hz
   have hw : den (zeta*w)=p := by
      have h1:= mul_le_mul_of_nonneg_left hu (le_of_lt zp)
      have h2:= mul_le_mul_of_nonneg_left hz (le_of_lt zp)
      unfold den clip
      rw [max_eq_right (by rw [hh]; linarith),min_eq_right (by linarith),hh]
      field_simp [ne_of_gt zp]
   rw [divisor,hw]
   field_simp [ne_of_gt (show 0<p by linarith)]

end Ask
end
end ExactDerandomization.At

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_CompressionBounds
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
lemma maxnear {x a y b t : ℝ}
    (h:|x-y| ≤ t) (e:|a-b|≤t) : |max x a-max y b| ≤ t := by
  rw [abs_le] at *
  grind

end
end ExactDerandomization.Buf

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_CounterPrograms
attribute [-instance] _root_.OAI.ExactDerandomization.Analysis.Affine.frame_NE _root_.OAI.ExactDerandomization.Analysis.Affine.square_punc _root_.OAI.ExactDerandomization.Analysis.Env.pathFin _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Bounded natural-register programs and their realization by finite deterministic machines.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Counter

lemma dirs_zero (n d : ℕ) : dirs n d 0 = fun _ => false := by
  induction d with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ d ih =>
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [dirs, ih]

lemma digits_zero (n d : ℕ) : digits n d 0 = fun _ => ⟨0, by omega⟩ := by
  induction d with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ d ih =>
    funext i
    refine Fin.cases ?_ ?_ i <;> simp [digits, digit, ih]

lemma quot_bound {n d a : ℕ} (h : a < (n+2)^(d+1)) :
    a/(n+2) < (n+2)^d :=
  (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ] using h)

lemma eq_zero_obs (x : Word) (d a : ℕ) (h : a < (x.length+2)^d) :
    (∀ i, obs x d a i = .leftMarker) ↔ a = 0 := by
  refine ⟨?_, fun e i => ?_⟩
  · induction d generalizing a with
    | zero => simpa using Nat.lt_one_iff.mp h
    | succ d ih =>
      intro hp
      have high := (ih (a/(x.length+2)) (quot_bound h)) fun i =>
        by simpa [obs, digits] using hp (Fin.succ i)
      have low := marker_left.1 (hp 0)
      simp [digits,digit,high] at low
      have := Nat.mod_add_div a (x.length+2)
      rw [high, low] at this
      simpa [eq_comm] using this
  · simp [obs, e, digits_zero, readInput]

lemma symbol_obs (x : Word) (d a : ℕ) (h : a < (x.length+2)^d) :
    symbol d (obs x d a) = scan x a := by
  cases d with
  | zero =>
    have : a=0 := by simpa using h
    simp [symbol, this]
  | succ d =>
    have ih := eq_zero_obs x d (a/(x.length+2)) (quot_bound h)
    simp only [symbol, obs, digits, Fin.cons_succ, Fin.cons_zero]
    by_cases hh : a < x.length+2
    · have h0 : a/(x.length+2)=0 := Nat.div_eq_of_lt hh
      simp [digit, h0, digits_zero, scan, hh, Nat.mod_eq_of_lt hh]
    · have h0 : a/(x.length+2) ≠ 0 := Nat.ne_of_gt (
        Nat.div_pos (by omega) (by omega))
      simp [obs] at ih
      simp [ih, scan, hh]

lemma low_steps (up) (x : Word) (d a b : ℕ)
    (he : a/(x.length+2) = b/(x.length+2))
    (hf : spills up (dir (a/(x.length+2))) (readInput x (digit x.length a)) = false)
    (hs : (shift up (dir (a/(x.length+2)))).moveInput (digit x.length a) =
       digit x.length b) : steps up x (d+1) a b := by
  simp only [steps, dirs, digits, steps.dirs_needs_move, obs, attempt, Fin.cons_zero,
     hf, Bool.false_eq_true, ↓reduceIte]
  rw [← he]
  refine ⟨rfl, fun i => ?_⟩
  refine Fin.cases ?_ ?_ i
  · simpa using hs
  · simp [Direction.moveInput]

lemma high_steps (up) (x : Word) (d a b : ℕ)
    (he : (!(dir (a/(x.length+2)))) = dir (b/(x.length+2)))
    (hf : spills up (dir (a/(x.length+2))) (readInput x (digit x.length a)) = true)
    (hs : digit x.length a = digit x.length b)
    (hh : steps up x d (a/(x.length+2)) (b/(x.length+2))) :
    steps up x (d+1) a b := by
  simp only [steps, steps.dirs_needs_move] at *
  simp only [obs, dirs, digits, attempt, Fin.cons_zero, Fin.cons_succ, hf, ↓reduceIte, he, eq_self]
  constructor
  · congr 1; exact hh.1
  · intro i
    refine Fin.cases ?_ ?_ i
    · simpa [Direction.moveInput] using hs
    · intro j; simpa using hh.2 j

lemma attempt_both (x : Word) (d a : ℕ) (h : a+1<(x.length+2)^d) :
    steps true x d a (a+1) ∧ steps false x d (a+1) a := by
  induction d generalizing a with
  | zero => simp at h
  | succ d ih =>
    let n := x.length
    let q := a / (n+2)
    let l := a % (n+2)
    have hl : l < n+2 := Nat.mod_lt _ (by omega)
    have ha : l+(n+2)*q=a := Nat.mod_add_div a _
    have he : a+1 = (l+1)+(n+2)*q := by omega
    have ha1 : (a+1)/(n+2) = (l+1)/(n+2)+q := by
      rw [he, Nat.add_mul_div_left _ _ (by omega)]
    have ha2 : (a+1)%(n+2) = (l+1)%(n+2) := by
      rw [he,Nat.add_mul_mod_self_left]
    have h0 : a%(x.length+2)=l := rfl
    by_cases hm : l+1<n+2
    · have h1 : (a+1)/(x.length+2)=a/(x.length+2) := by
        rw [ha1, Nat.div_eq_of_lt hm, Nat.zero_add]
      have h2 : (a+1)%(x.length+2)=l+1 := Eq.trans ha2 (Nat.mod_eq_of_lt hm)
      cases e : dir (a/(x.length+2)) <;>
        (refine ⟨low_steps _ _ _ _ _ h1.symm ?_ ?_, low_steps _ _ _ _ _ h1 ?_ ?_⟩ <;>
          simp [spills, digit, shift, goLeft, e, h1, Direction.moveInput, Fin.ext_iff,
            Fin.rev] <;> omega)
    · have hm' : l+1=n+2 := by omega
      have h1 : (a+1)/(x.length+2)=a/(x.length+2)+1 := by
        rw [ha1,hm', Nat.div_self (by omega), Nat.add_comm]
      have h2 : (a+1)%(x.length+2)=0 := ha2.trans (by rw [hm', Nat.mod_self])
      have hk := quot_bound h
      rw [h1] at hk
      have hg := ih _ hk
      cases e : dir (a/(x.length+2)) <;>
        (constructor
         · refine high_steps _ _ _ _ _ ?_ ?_ ?_ ?_
           · simp [h1]
           · simp [digit,spills,e,goLeft,Fin.rev]; omega
           · simp [h1,e,digit,Fin.ext_iff,Fin.rev]; omega
           · rw [h1]; exact hg.1
         · refine high_steps _ _ _ _ _ ?_ ?_ ?_ ?_
           · simp [h1]
           · simp [digit,h1,spills,e,goLeft,Fin.rev]; omega
           · simp [h1,e,digit,Fin.ext_iff,Fin.rev]; omega
           · rw [h1]; exact hg.2)

lemma adj_spec (d : ℕ) (b : Direction) (a : ℕ) (x : Word)
    (h : a<(x.length+2)^d) (h' : ch b a < (x.length+2)^d) :
    let q := adj d b (dirs x.length d a) (obs x d a)
    q.1 = dirs x.length d (ch b a) ∧
      ∀ i, (q.2 i).moveInput (digits x.length d a i) = digits x.length d (ch b a) i := by
  cases b with
  | stay => exact ⟨rfl, fun _ => rfl⟩
  | right => exact (attempt_both x d a h').1
  | left =>
    simp only [adj, symbol_obs x d a h, scan_is_zero, ch]
    split
    · rename_i e; subst a; exact ⟨rfl, fun _ => rfl⟩
    · match a with
      | c+1 =>
        simpa [steps, steps.dirs_needs_move] using (attempt_both x d c h).2

end ExactDerandomization.Counter

end

section

/-!
A finite-control, natural-register while-program implementation device.
CM source semantics has unbounded natural counters, left motion clipped at zero,
read of symbol at counter address (off-data is Right, hence Left iff zero).
To compile to Machine we must prove all counters at all steps are of polynomial
magnitude. Only a fixed number of counters is ever used.
-/

namespace ExactDerandomization.Counter

variable {S : Type}

namespace CM

variable (p : CM S)

theorem Runs.fits {x : Word} {k : ℕ} {c : Store} {s b} (h : p.Runs x k s c b) :
    Fit c k := by cases h <;> assumption

open Table

lemma rep_step {m d : ℕ} (x : Word) (s : S) (c : Store) (coin) (j : Jump S)
    (ep : p.prog s = .inr j) (hm : j.atReg < m)
    (ha : Fit c ((x.length+2)^d)) (hb : Fit (j.apply x c).2 ((x.length+2)^d)) :
    (p.tab m d).step x coin (rep x.length m d s c) =
       rep x.length m d (j.apply x c).1 (j.apply x c).2 := by
  let a := j.op (scan x (c j.atReg))
  let b (i : Fin m) : Direction := if j.atReg=i.val then a.2 else .stay
  have hs (i : Fin m) := adj_spec d (b i) (c i) x (ha _) (hb i)
  simp only [TM.step, rep, tab, ep, hm, ↓reduceDIte, TM.applyAct, Jump.apply]
  rw [symbol_obs x d (c j.atReg) (ha j.atReg)]
  refine Conf.ext (Prod.ext rfl (funext fun i => (hs i).1)) ?_ ?_ ?_
  · exact funext fun i => (hs i.1).2 i.2
  · exact funext fun e => Empty.elim e
  · exact funext fun e => Empty.elim e

/-- A Runs derivation supplies an input-dependent but tape-independent clock. -/
theorem realize {x : Word} {m d : ℕ}
    (hm : ∀ s j, p.prog s = .inr j → j.atReg < m)
    {s : S} {c : Store} {b : Bool} (h : p.Runs x ((x.length+2)^d) s c b) :
    ∀ t, (∀ coins, (p.tab m d).run x coins t = rep x.length m d s c) →
      ∃ u, ∀ coins, (p.tab m d).out ((p.tab m d).run x coins u).state = some b := by
  induction h with
  | stop s c b hc es =>
    intro t ht; exact ⟨t, fun coins => by rw [ht]; simp [rep, tab, es]⟩
  | @more s c s' c' b j hc es ea h ih =>
    intro t ht
    refine ih (t+1) fun coins => ?_
    have he := p.rep_step (m:=m) x s c (coins t) j es (hm s j es) hc
        (by rw [ea]; exact h.fits)
    rw [TM.run, ht, he, ea]

theorem gives_L [Finite S] (A : Language) (d : ℕ)
    (h : ∀ x : Word, ∃ b : Bool, (b=true ↔ x∈A) ∧
           p.Runs x ((x.length+2)^d) p.start (fun _ => 0) b) : A ∈ L := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let cnt (s : S) := (p.prog s).elim (fun _=>0) fun j => j.atReg
  let m : ℕ := 1+∑ s:S, cnt s
  have hm : ∀ s j, p.prog s = .inr j → j.atReg < m := by
    intro s j e
    have := Finset.single_le_sum (s:=Finset.univ) (f:=cnt) (fun _ _ => Nat.zero_le _)
       (Finset.mem_univ s)
    have : cnt s = j.atReg := by simp [cnt, e]
    dsimp only [m]
    omega
  let Q := p.tab m d
  let : Nonempty S := ⟨p.start⟩
  let num := @TM.number (S × (Fin m → Fin d → Bool)) _ _
  let f := Fintype.equivFin Empty
  let g := Fintype.equivFin (Fin m × Fin d)
  refine ⟨_,_,_,Q.reindex num f g,TM.det_reindex _ _ _ _ (fun _ _ _=>rfl), ?_, ?_⟩
  · exact ⟨1, Nat.one_pos, fun x coins t => by rw [TM.space_reindex]; simp [TM.spaceThrough]⟩
  · intro x
    obtain ⟨b,eb,hb⟩ := h x
    have hi (coins : CoinTape) : Q.run x coins 0 =
        rep x.length m d p.start (fun _ => 0) := by
      refine Conf.ext ?_ ?_ (funext fun e => Empty.elim e) (funext fun e => Empty.elim e)
      · simp [Q, TM.run, TM.init, tab, rep, dirs_zero]
      · simp [Q, TM.run, TM.init, rep, digits_zero]
    obtain ⟨u,hu⟩ := p.realize hm hb 0 hi
    exact ⟨u,b,eb,fun coins => by rw [TM.out_reindex]; exact hu coins⟩

end CM
end ExactDerandomization.Counter

end

section

namespace ExactDerandomization.Counter

namespace Cmd

variable {S : Type}

lemma compile {x k p a c} (h : Run x k p a c) {P : CM S} :
    ∀ (f : Node p → S) y b, (∀ u, P.prog (f u) = .inr (code p f y u)) →
      P.Runs x k y c b → P.Runs x k (f (enter p)) a b := by
  induction h with
  | @atom i d a b e ha hb =>
    intro f y v h hp
    apply CM.Runs.more (code _ _ _ (enter (.atom i d))) ha (h _) _ hp
    simp only [code, Jump.apply,e]
  | @seq p q a b c hab hbc ihp ihq =>
    intro f y v h hp
    apply ihp (fun u => f (Sum.inl u)) (f (Sum.inr (enter q))) v
    · exact fun u => h (Sum.inl u)
    exact ihq (fun u => f (Sum.inr u)) y v (fun u => h (Sum.inr u)) hp
  | @yes i t a b p q e hab ih =>
    intro f y v h hp
    have he := ih (fun u=> f (Sum.inr (Sum.inl u))) y v
         (fun u => h (Sum.inr (Sum.inl u))) hp
    refine CM.Runs.more (code _ _ _ (enter (.bif i t p q))) hab.fits.1 (h _) ?_ he
    simp [code, enter, Jump.apply, cond] at *
    rw [ite_eq_left e]
  | @no i t a b p q e hab ih =>
    intro f y v h hp
    have he := ih (fun u=> f (Sum.inr (Sum.inr u))) y v
         (fun u => h (Sum.inr (Sum.inr u))) hp
    refine CM.Runs.more (code _ _ _ (enter (.bif i t p q))) hab.fits.1 (h _) ?_ he
    dsimp only [cond] at e
    simp [code, enter, Jump.apply,e]
  | @endLoop i t a p h ha =>
    intro f y v he hp
    refine CM.Runs.more (code _ _ _ (enter (.loop i t p))) ha (he _) ?_ hp
    dsimp only [cond] at h
    simp [code, enter, Jump.apply,h]
  | @iter i t a b c p h hab hbc ihp ihq =>
    intro f y v he hp
    have hu := ihp (fun u=> f (Sum.inr u)) (f (Sum.inl ())) v
         (fun u => he (Sum.inr u)) (ihq f y v he hp)
    refine CM.Runs.more (code _ _ _ (enter (.loop i t p))) hab.fits.1 (he _) ?_ hu
    dsimp only [cond] at h
    simp [code, enter, Jump.apply,h]

theorem while_L (p : Cmd) (i d : ℕ) (A : Language)
    (h : ∀ x : Word, ∃ c, Run x ((x.length+2)^d) p (fun _=>0) c ∧
        (c i ≠ 0 ↔ x∈A)) : A ∈ L := by
  apply CM.gives_L (p.mach i) A d
  intro x
  obtain ⟨c,e,h⟩ := h x
  let v := decide (scan x (c i) ≠ .leftMarker)
  refine ⟨v, by simp [v, scan_is_zero,h], compile e (fun u=>Sum.inr (Sum.inr u)) (Sum.inl ()) v
    (fun _ => rfl) ?_⟩
  apply CM.Runs.more _ e.fits.2 rfl _ (
     CM.Runs.stop (Sum.inr (Sum.inl v)) c v e.fits.2 rfl)
  simp [Jump.apply,v]

end Cmd
end ExactDerandomization.Counter

end

section

/-! Closure layer: symbolic natural-valued expressions evaluable by a
polynomial-magnitude counter program. Locality binds the expression to finitely
many arguments so scratch registers can be hidden. -/

namespace ExactDerandomization.Counter

lemma E.gives_L {f : NE} (h : E f) (A : Language) (e : ∀ x, f x (fun _=>0)≠0 ↔ x∈A) :
    A ∈ L := by
  obtain ⟨l,g⟩ := h.2 0
  obtain ⟨p,d,_,hp⟩ := g l le_rfl
  refine Cmd.while_L p 0 d A (fun x=>⟨_,
    (hp x (fun _=>0) (x.length+2) le_rfl (fun _ _=>rfl) (fun _=>by simp)).1,?_⟩)
  simpa [setE] using e x

end ExactDerandomization.Counter

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ConfigurationGraph
attribute [-instance] _root_.OAI.ExactDerandomization.Analysis.Env.pathFin _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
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

lemma runs_out (x : Word) (coins : CoinTape) (t) :
    (runs M x coins t).out M = M.output (M.run x coins t).state := by
  rw [out,(runs_OK M x coins t).state]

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

lemma step_true (e : Space P) (x coins t) (h : t<P.clock x) :
    P.next x (P.walker x coins t) (coins t) =
      some (P.walker x coins (t+1)) ∧ P.fin x (P.walker x coins t) = false := by
  obtain ⟨H,G,S⟩ := P.visited e x coins t (le_of_lt h)
  obtain ⟨_,T,_⟩ := P.visited e x coins (t+1) h
  simp only [R.runs] at T
  simp only [next,fin,H,G,S,h,T,true_and,ite_true, if_true]
  simp [walker,R.runs,Nat.ne_of_lt h]

lemma pr_end (e : Space P) (x coins) :
    P.pr x (P.walker x coins (P.clock x)) =
      if P.mach.output (P.mach.run x coins (P.clock x)).state = some true then 1 else 0 := by
  obtain ⟨H,G,S⟩ := P.visited e x coins (P.clock x) le_rfl
  rw [pr_eq]
  simp [avg,reward,fin,next,H,G,S,payoff,R.runs_out]

lemma same (x : Word) (coins₁ coins₂ : CoinTape) (t : ℕ)
    (h : ∀ j<t, coins₁ j=coins₂ j) :
    P.walker x coins₁ t=P.walker x coins₂ t := by
  unfold walker; congr 1
  induction t with
  | zero=>rfl
  | succ t ih=> rw [R.runs,h t (by omega), ih (fun j hj=>h j (by omega)), ← R.runs]

lemma fair (e : Space P) (x : Word) :
    P.pr x (P.first x)=P.mach.acceptanceProbability x (P.clock x) := by
  let k := P.clock x
  let f (b : Tapes k) (t) := P.walker x (Machine.extendCoins b) t
  let g (t) (b : Tapes k) := P.pr x (f b t)
  have HH (t) (ht : t<k) (b : Tapes k) :
      g t b = (g (t+1) b + g (t+1) (Toggle ⟨t,ht⟩ b))/2 := by
    let i : Fin k := ⟨t,ht⟩
    let l := Toggle i b
    let w := Machine.extendCoins
       (t:=k)
    have hv : f b t=f l t := by
      apply P.same
      intro j hj
      have hk : j<k := by omega
      have hne : i.val≠j := by dsimp [i]; omega
      have hne' : i ≠ ⟨j,hk⟩ := fun h=>hne (congrArg Fin.val h)
      simp [Machine.extendCoins, l, Toggle,hk,hne']
    obtain ⟨hn,Hp⟩ := P.step_true e x (w b) t ht
    obtain ⟨hn',-⟩ := P.step_true e x (w l) t ht
    have h1 : w b t=b i := Machine.extendCoins_apply b i
    have h2 : w l t= (!b i) :=
      (Machine.extendCoins_apply l i).trans (by simp [l,Toggle])
    rw [h1] at hn
    rw [h2] at hn'
    change P.next x (f b t) (b i)=some (f b (t+1)) at hn
    change P.next x (f l t) (!b i)=some (f l (t+1)) at hn'
    change P.fin x (f b t)=false at Hp
    rw [← hv] at hn'
    change P.pr x (f b t) = (P.pr x (f b (t+1)) + P.pr x (f l (t+1))) / 2
    rw [pr_eq]
    cases h : b i <;> simp only [h, Bool.not_true,Bool.not_false] at hn hn' <;>
      simp [reward,Hp,avg,payoff,hn,hn',add_comm]
  have hs (t) (ht : t≤k) : ∑ b, g 0 b= ∑ b, g t b := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have hlt : t<k := ht
      rw [ih (by omega)]
      calc
        _ = ∑ b, (g (t+1) b+g (t+1) (Toggle ⟨t,hlt⟩ b))/2 :=
             Finset.sum_congr rfl (fun b _=> HH t hlt b)
        _ = _ := by
          rw [← Finset.sum_div, Finset.sum_add_distrib,Fintype.sum_equiv
             (Toggle ⟨t,hlt⟩) _ (g (t+1)) (fun b=>rfl)]
          ring
  let p (b : Tapes k) := P.mach.output (P.mach.run x (Machine.extendCoins b) k).state = some true
  let : DecidablePred p := fun i => inferInstanceAs (Decidable (_ = some true))
  have hv (b) : g k b = if p b then 1 else 0 := P.pr_end e x _
  have hz (b) : g 0 b = P.pr x (P.first x) := rfl
  have he := hs k le_rfl
  simp only [hz,hv] at he
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at he
  unfold Machine.acceptanceProbability
  rw [eq_div_iff (by positivity),mul_comm]
  change (2:ℚ)^k * P.pr x (P.first x) = _
  rw [Finset.card_filter]
  simpa using he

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
-- module Solutions.OAIQ527.Logspace_EstimatorBounds
attribute [-instance] _root_.OAI.ExactDerandomization.Grain.Print.instSubsingletonSaltOfNatNat
attribute [-simp] _root_.OAI.ExactDerandomization.SiteX.Line.rolfe _root_.OAI.ExactDerandomization.SiteX.Line.rolff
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

lemma box0 (i) : 0<box i := by unfold box; positivity
lemma dry0 (i) : 0<dry i := by unfold dry; have := box0 i; positivity
lemma box_one (i) : 1≤box i := by unfold box; exact one_le_pow₀ (by norm_num)
lemma dry_one (i) : dry i ≤ 1 := by unfold dry; exact inv_le_one_of_one_le₀ (box_one i)
lemma boxP (i j : ℕ) : box (i+j)=box i*box j := pow_add ..
lemma dryP (i j : ℕ) : dry (i+j)=dry i*dry j := by simp only [dry,boxP,mul_inv]
lemma boxM (i j) : box (i*j)=(box i)^j := pow_mul ..
lemma dryM (i j) : dry (i*j)=(dry i)^j := by simp only [dry,boxM,inv_pow]
lemma unify (i) : box i * dry i=1 := by unfold dry; rw [mul_inv_cancel₀ (box0 i).ne']
lemma reunite (i) : dry i*box i=1 := by rw [mul_comm,unify]
lemma box_mono : Monotone box := by
   intro a b e; unfold box; gcongr; linarith
lemma dry_mono : Antitone dry := by
   intro a b e; unfold dry; exact inv_anti₀ (box0 a) (box_mono e)

lemma exp_big (n : ℕ) : n+1≤2^n := by
   induction n with
   | zero=>simp
   | succ n ih=> rw [pow_succ]; omega
lemma box_big (n : ℕ) : (n:ℝ)+1≤box n := by unfold box; exact_mod_cast exp_big n

lemma invsum (n : ℕ) : ∑ i∈ range n,dry i = 2-2*dry n := by
   induction n with
   | zero=> norm_num [dry,box]
   | succ n ih=> rw [sum_range_succ,ih,dryP]
                 norm_num [dry,box] <;> ring
lemma thinSum (F : Domain) : ∑ i∈F,dry i ≤2 := by
   let n:=1+∑ i∈F,i
   have he : F⊆range n := by
      intro i hi; have hs:i ≤ ∑ i∈F,i:=single_le_sum (f:=fun i=>i) (fun _ _=> Nat.zero_le _) hi
      apply mem_range.mpr; dsimp only [n]; omega
   apply le_trans (sum_le_sum_of_subset_of_nonneg he (fun i hi _=>(dry0 i).le))
   rw [invsum]; linarith [dry0 n]

lemma gap_end (L : ℕ) : gapD L (L-1)=1 := by simp [gapD]
lemma gapD_pos (L i) : 1≤gapD L i :=  show 0<gapD L i from pow_pos (by omega) _
lemma lift_one (b L i) : 1≤liftB b L i := box_one _

end
end ExactDerandomization.Est

end

section

/-! Measures used in the uncompressed and compressed comparisons. -/
set_option synthInstance.maxSize 2048
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Finset

variable {n w : ℕ} [Fact n.Prime]

namespace Axis
variable (d : Axis)

lemma vi_apply (f : Vertex n w) :
    d.vi f=scaleM d.N d.u * av (fun s=>∑ i∈src d.S d.u s,f s i) := rfl
lemma ti_apply (f : TableF n w) :
    d.ti f=scaleM d.N d.u * av (fun s=>∑ i∈src d.S d.u s,
        ∑ j∈dst d.S d.a s,f s i j) := rfl

lemma vi_mono {f g : Vertex n w} (e : ∀ s i, i∈src d.S d.u s → f s i≤g s i) :
    d.vi f≤d.vi g := by
  rw [vi_apply,vi_apply]
  exact mul_le_mul_of_nonneg_left (av_mono (fun i=>sum_le_sum (e i))) (scaleM_nn ..)
lemma ti_mono {f g : TableF n w} (e : ∀ s i j, i∈src d.S d.u s → j∈dst d.S d.a s →
                                     f s i j≤ g s i j) : d.ti f≤ d.ti g :=
   d.vi_mono fun s i hi=>sum_le_sum fun j hj=>e s i j hi hj

lemma conditional (f : TableF n w) :
    d.ti f=
      scaleM d.N d.u*∑ i∈d.S,∑ j∈d.S,
            pct n d.u*pct n d.a*Env.cond d.u d.a (↑i:ZMod n) (↑j:ZMod n)
                                   (fun s=>f s i j) := by
  have he (s:X n w) :
      ∑ i∈src d.S d.u s,∑ j∈dst d.S d.a s,f s i j=∑ i∈d.S,∑ j∈d.S,
       (if Env.mask d.u d.a (↑i:ZMod n) (↑j:ZMod n) s then f s i j else 0) := by
    unfold src dst retain Env.mask
    rw [sum_filter]
    apply sum_congr rfl; intro i hi
    rw [sum_filter]; split
    · next e=>simp [e]
    · next e=>simp [e]
  rw [ti_apply]; simp_rw [he, av_sum]
  congr! 2
  apply sum_congr rfl; intro j _
  apply Env.two_cond

lemma vi_const {S : Domain} (l : ℕ) :
    av (fun s:X n w=> (#(src S l s) : ℝ)) = #S*pct n l := by
  rw [av_prod]
  simp_rw [src,av_const]
  exact tally_av ..
lemma vi_one (hl:2^d.u ≤ n) (hc : d.S.card≤d.N) :
    d.vi (fun (_:X n w) _=> (1:ℝ)) ≤ 16 := by
  rw [vi_apply]
  simp only [sum_const,nsmul_eq_mul,mul_one,vi_const]
  obtain e|e:=Nat.eq_zero_or_pos d.N
  · simp [scaleM,e]
  have he:= (pct_bounds hl).2
  have hz : (0:ℝ)<d.N := by exact_mod_cast e
  have hv : (d.S.card:ℝ)≤d.N := by exact_mod_cast hc
  unfold scaleM
  rw [← div_eq_inv_mul, div_le_iff₀ (mul_pos hz (rate_pos _))]
  have hp := pct_pos (NeZero.pos n) d.u
  nlinarith [mul_le_mul_of_nonneg_left he (show 0≤(d.N:ℝ) by linarith)]

lemma von_four (f : Vertex n w) : d.von f^4=d.vi (fun i j=>f i j^4) := by rw [von,Meter.L4]; rfl
lemma ton_four (f : TableF n w) : d.ton f^4=d.ti (fun i j k=>f i j k^4) := by rw [ton,Meter.L4]; rfl

end Axis

lemma panel_const (k l) (x y : ℕ) (f : Analysis.Channel n→Analysis.Channel n→ℝ) :
  @Env.cond n w _ k l (↑x:ZMod n) (↑y:ZMod n) (fun s=> f s.1 s.2.1) =
    atP k (↑x:ZMod n) (fun i=>atP l (↑y:ZMod n) (fun j=>f i j)) := by
  unfold Env.cond atP; simp only [av_prod,Env.outward,av_const]

end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 2048
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Finset

variable {n w : ℕ} [Fact n.Prime]

namespace Axis
variable (d : Axis)
lemma tn0 (f : TableF n w) : 0 ≤ d.ton f := Meter.Lnn ..
lemma vn0 (f : Vertex n w) : 0 ≤ d.von f := Meter.Lnn ..
lemma tscale (f : TableF n w) (c) :
    d.ton (fun i j x=>c*f i j x) = |c| *d.ton f := Meter.Lmul ..
lemma vscale (f : Vertex n w) (c) :
    d.von (fun i j=>c*f i j) = |c| *d.von f := Meter.Lmul ..
lemma tplus (f g : TableF n w) :
    d.ton (fun i j x=>f i j x+g i j x) ≤ d.ton f+d.ton g := Meter.mink ..
lemma vplus (f g : Vertex n w) :
    d.von (fun i j=>f i j+g i j) ≤d.von f+d.von g := Meter.mink ..
lemma tseries {A : Type} (f : A → TableF n w) (S : Finset A) :
    d.ton (fun i j x=>∑ s∈S,f s i j x) ≤∑ s∈S,d.ton (f s) := by
    classical
    induction S using Finset.induction_on with
    | empty=>simp [ton,Meter.L,Meter.m4,Meter.I0,fourth]
    | @insert a S ha h=>
      simp only [sum_insert ha]
      exact le_trans (d.tplus (f a) _) (add_le_add_right h _)
lemma vseries {A : Type} (f : A → Vertex n w) (S : Finset A) :
    d.von (fun i j=>∑ s∈S,f s i j) ≤∑ s∈S,d.von (f s) := by
    classical
    induction S using Finset.induction_on with
    | empty=>simp [von,Meter.L,Meter.m4,Meter.I0,fourth]
    | @insert a S ha h=>
      simp only [sum_insert ha]
      exact le_trans (d.vplus (f a) _) (add_le_add_right h _)

lemma tm_le {f : TableF n w} {c} (h:0 ≤ c) :
    d.ton f ≤ c ↔ d.ti (fun i j x=> f i j x^4) ≤ c^4 := Meter.LP _ h
lemma vm_le {f : Vertex n w} {c} (h:0 ≤ c) :
    d.von f ≤ c↔ d.vi (fun i j=> f i j^4) ≤ c^4 := Meter.LP _ h

lemma torder {f g : TableF n w}
    (h:∀ s i j,i∈src d.S d.u s→ j∈dst d.S d.a s→ |f s i j| ≤ g s i j) :
    d.ton f ≤ d.ton g := by
  apply (d.tm_le (d.tn0 g)).2
  rw [d.ton_four]
  exact d.ti_mono fun s i j he hh=>by
    rw [← Meter.abs4 (f s i j)]; exact pow_le_pow_left₀ (abs_nonneg _) (h s i j he hh) 4
lemma vorder {f g : Vertex n w} (h:∀ s i,i∈src d.S d.u s→|f s i| ≤ g s i) :
    d.von f≤ d.von g := by
  apply (d.vm_le (d.vn0 g)).2
  rw [d.von_four]
  exact d.vi_mono fun s i he=>by rw [← Meter.abs4 (f s i)]; exact pow_le_pow_left₀ (abs_nonneg _) (h s i he) 4
lemma tmul (f : TableF n w) (c:ℝ) : d.ti (fun i j k=>c*f i j k)=c*d.ti f := Meter.scl ..

end Axis
end
end ExactDerandomization.Est

end

section

/-! Averaging on the rate conditions, without any frozen bits.
In this calculation w=0. The outer variant uses deterministic exact
endpoint equality. -/
set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Finset

variable {n : ℕ} [Fact n.Prime]

/-- index-based probability scale factoring -/
lemma pct_c0 (n : ℕ) [Fact n.Prime] : pct n 0=1 := by
   rw [pct, side_zero (NeZero.pos n),div_self]; norm_num
   exact Nat.cast_ne_zero.mpr (NeZero.ne n)
lemma rr (i) : rate i = dry i^4 := rfl

namespace Axis
variable (d : Axis)

lemma fdet (f : Mat) : d.fm (n:=n) (fun _=>f)=f := by ext; simp [fm,Env.cond,av_const]
lemma vdet (f : Vec) : d.vm (n:=n) (fun _=>f)=f := by ext; simp [vm,Env.cond,av_const]
lemma fscalar (c : ℝ) (f : Pics n) i j :
    d.fm (fun s i j=> c*f s i j) i j = c*d.fm f i j := by rw [fm,fm,Env.cond,Env.cond]; rw [av_cmul]
lemma fmean_sub (f g : Pics n) i j :
    d.fm (fun s i j=> f s i j-g s i j) i j=d.fm f i j-d.fm g i j := by
   rw [fm,fm,fm,Env.cond,Env.cond,Env.cond,av_sub]
lemma vmean_sub (f g : Paint n) i :
    d.vm (fun s i=> f s i-g s i) i=d.vm f i-d.vm g i := by
   rw [vm,vm,vm,Env.cond,Env.cond,Env.cond,av_sub]

lemma eqfm {f g : Pics n} {i j:ℕ} (h:∀ s,
    hit d.u (↑i:ZMod n) s.1 → hit d.a (↑j:ZMod n) s.2.1 → f s i j=g s i j) :
    d.fm f i j=d.fm g i j := by
   unfold fm Env.cond
   apply congrArg av; ext x
   exact h _ (Env.hits ..).1 (Env.hits ..).2

lemma eqvm {f g : Paint n} {i:ℕ} (h:∀ s,hit d.u (↑i:ZMod n) s.1 → f s i=g s i) :
    d.vm f i=d.vm g i := by
   unfold vm Env.cond
   apply congrArg av; ext x
   exact h _ (Env.hits ..).1

lemma fpivot (f : Pics n) :
    d.ti f=scaleM d.N d.u*∑ i∈d.S,∑ j∈d.S, pct n d.u*pct n d.a*d.fm f i j :=
    d.conditional f
lemma vpivot (f : Paint n) :
    d.vi f=scaleM d.N d.u*∑ i∈d.S,pct n d.u*d.vm f i := by
   rw [vi_apply]; congr 1
   have he (s:Pool n) :
       ∑ i∈src d.S d.u s,f s i=∑ i∈d.S,if Env.mask d.u 0 (↑i:ZMod n) 0 s then f s i else 0 := by
      unfold src retain; rw [sum_filter]; simp [Env.mask,allhit]
   simp_rw [he,av_sum]
   refine sum_congr rfl fun i hi=>?_
   unfold vm; rw [Env.two_cond,pct_c0,mul_one]

lemma ftest {f g : Pics n} (h:∀ i∈d.S,∀ j∈d.S,d.fm f i j≤ d.fm g i j) :
    d.ti f ≤ d.ti g := by
   rw [d.fpivot,d.fpivot]
   refine mul_le_mul_of_nonneg_left ?_ (scaleM_nn ..)
   exact sum_le_sum fun i hi=>sum_le_sum fun j hj=>mul_le_mul_of_nonneg_left (h i hi j hj)
                         (mul_nonneg (pct_pos (NeZero.pos _) _).le (pct_pos (NeZero.pos _) _).le)

lemma fnorm (f : Pics n) : d.ton (n:=n) (w:=0) (fun _=> d.fm f) ≤ d.ton f := by
   apply (d.tm_le (d.tn0 _)).mpr
   rw [d.ton_four]
   apply d.ftest; intro i hi j hj
   unfold fm Env.cond
   rw [av_const]; apply av_four_le

end Axis

end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Finset

variable {n : ℕ} [Fact n.Prime]

lemma shrink {a b} (h:a≤b) : rate b/rate a=dry (b-a)^4 := by
   have he : rate b=dry (b-a)^4*rate a := by
      calc rate b=dry (b-a+a)^4 := by rw [Nat.sub_add_cancel h,rr]
           _ = _ := by rw [dryP,rr,mul_pow]
   rw [he,mul_div_cancel_right₀ _ (rate_pos _).ne']
lemma swell {a b} (h:a≤b) : rate a/rate b=box (b-a)^4 := by
   rw [← inv_div (rate b),shrink h,dry,inv_pow]
   simp
lemma paypos (a k) : 0 < salary a k := by
   unfold salary; split
   · exact box0 _
   exact pow_pos (dry0 _) _

omit [Fact (Nat.Prime n)] in
lemma from_cap {K : ℝ} {f : Pics n} (h:RCap K f) s i j :
    0≤f s i j ∧ f s i j≤K^4 := by
   obtain ⟨hh,he⟩:=h s i j
   exact ⟨hh,le_trans (le_of_eq (fourth_four hh).symm) (pow_le_pow_left₀ (fourth_nn _) he _)⟩

namespace Axis
variable (d : Axis)

lemma ton_subnorm (f : Pics n) : d.ton (fun s i j=> |f s i j|)=d.ton f := Meter.Labs ..

lemma root_fee {f g : Pics n} {K} (h:RCap K f) (e:RCap K g) (hp : 1≤K) :
    d.ton (fun s i j=> f s i j-g s i j) ≤4*K^3*d.terr f g := by
   let a : Pics n := fun s i j=> fourth (f s i j)-fourth (g s i j)
   have hz : 0≤4*K^3 := by positivity
   change _≤4*K^3*d.ton a
   rw [← d.ton_subnorm a,← abs_of_nonneg hz,← d.tscale]
   refine d.torder fun s i j hv hh=>?_
   obtain ⟨h1,h2⟩:=h s i j; obtain ⟨h3,h4⟩:=e s i j
   exact ordinary h1 h3 h2 h4

end Axis
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Finset Affine Square

variable {n : ℕ} [Fact n.Prime]

private lemma empty_seam (x y : ZMod n) (k j) (s : Env.Slice n k j 0) :
    (@Env.exportP n 0 0 _ k j x y le_rfl 0 s) = Env.outward k j x y s := by
   unfold Env.exportP; congr 1
   cases s with
   | mk a s =>
   cases s with
   | mk b s=>
   cases s with
   | mk c p=>
   apply Prod.ext
   · rfl
   apply Prod.ext
   · rfl
   apply Prod.ext
   · rfl
   exact Subsingleton.elim ..

lemma ebb_nn : 0<ebb ∧ ebb<1 := by
   have h : 1≤10*gap0 := by linarith [gapFuel_pos]
   obtain ⟨h,h1⟩ := loss_bounds (γ:=Env.Choice) h
   unfold ebb; constructor <;> linarith
lemma find_lam (e : ℕ) : ∃ lam, Wind e lam := by
   have he : 0 < dry e ^4 /16 := div_pos (pow_pos (dry0 _) _) (by norm_num)
   obtain ⟨l,hl⟩ := exists_pow_lt_of_lt_one he ebb_nn.2
   exact ⟨l,by unfold Wind; linarith⟩
lemma blow {e lam} (h:Wind e lam) {a : ℕ} (he:0<a) :
    ebb^(lam*a)*16 ≤dry (e*a)^4 := by
   have hz := pow_le_pow_left₀ (show 0≤ebb^lam*16 by have :=ebb_nn.1; positivity) h a
   rw [pow_mul,dryM]
   unfold Wind at h
   apply le_trans (b:=(ebb^lam*16)^a) ?_
   · exact hz.trans_eq (by rw [← pow_mul,← pow_mul,mul_comm a])
   · rw [mul_pow]
     have hx : (16:ℝ)≤16^a := calc
        _ = (16:ℝ)^1 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) he
     exact mul_le_mul_of_nonneg_left hx (pow_nonneg (pow_nonneg ebb_nn.1.le _) _)

lemma blows {e lam} (h:Wind e lam) {a : ℕ} (he:0<a) (k j) (x y : ZMod n) (f : Pool n→ℝ) :
   Env.cond k j x y (fun s=> (Env.sampling k j x y (d:=0) (w:=0) le_rfl (lam*a) f s-
                           Env.cond k j x y f)^4) ≤
        dry (e*a)^4 * Env.cond k j x y (fun s=>f s^4) := by
   have hx:= @Env.sampler_est n 0 0 _ k j x y le_rfl 0 (lam*a) f
   let o:= Env.outward k j x y (w:=0)
   have hs (s:Env.Slice n k j 0) :
         @Env.panel n 0 0 _ k j x y le_rfl 0 f s=f (o s) := by
      change f (_:_)=_
      exact congrArg f (empty_seam x y k j s)
   dsimp only at hx
   unfold mass4 at hx
   simp_rw [hs,empty_seam x y k j] at hx
   rw [show @Env.panel n 0 0 _ _ _ x y le_rfl 0 f=(fun i=>f (o i)) from funext hs] at hx
   unfold Env.cond
   apply le_trans hx
   have hv : 0≤ av (fun s:Env.Slice n k j 0=> f (o s)^4) := av_nonneg _ fun _ => by positivity
   rw [← mul_assoc]
   exact mul_le_mul_of_nonneg_right (blow h he) hv

namespace Axis
variable (d:Axis)

lemma windF {e lam} (h:Wind e lam) {a:ℕ} (he:0<a) (f:Pics n) :
   d.ton (d.fluke (lam*a) f) ≤ dry (e*a)*d.ton f := by
   apply (d.tm_le (mul_nonneg (dry0 _).le (d.tn0 f))).2
   rw [mul_pow,d.ton_four,← d.tmul]
   apply d.ftest; intro i hi j hj
   rw [d.fscalar]
   exact blows h he _ _ _ _ (fun s=> f s i j)

end Axis

end
end ExactDerandomization.Est

end

section

namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Finset

namespace StepKey
variable (t : StepKey)

lemma allow_p (A M) : 0< allowance A M t := mul_pos (dry0 _) (box0 _)
lemma token_p (A M) : 0<t.token A M:=mul_pos (t.allow_p ..) (dry0 _)

lemma inactive {A M} (h:¬active A M t) : 1 ≤ allowance A M t := by
   unfold allowance
   have he := reunite (M/8)
   apply he.symm.le.trans (mul_le_mul_of_nonneg_left (box_mono (le_of_not_gt h)) (dry0 _).le)

lemma lower (k : ℕ) {v : StepKey} {B : ℕ} (hv : v.r<t.r) (ha:v.a≤ k+B)
    (hu:v.u≤t.u) (A m) :
    box (t.u-v.u)*allowance A m v ≤ box (2*B)*t.allowanceStep A m k := by
   unfold allowance allowanceStep allowance
   rw [mul_left_comm (box (t.u-v.u)),mul_left_comm (box (2*B)),← boxP,← boxP]
   apply mul_le_mul_of_nonneg_left (box_mono ?_) (dry0 _).le
   simp only
   have he:=Nat.mul_le_mul_left A (show v.r≤ t.r-1 by omega)
   omega

lemma budget_gap {M m} (h:m≤M) : dry (m/8)=dry (M/8)*box (M/8-m/8) := by
   let a:=m/8; let b:=M/8
   have hz:b=b-a+a:=by dsimp [a,b]; omega
   calc _ = dry (b-a+a)*box (b-a) := by
          rw [dryP,mul_comm (dry _*_),← mul_assoc,unify, one_mul]
        _ = _ := by change dry (b-a+a)*_=dry b*box _; congr 2; omega

lemma transfer {M m} (A k) (h:m≤M) (hp:0<t.r) :
    t.allowanceStep A m k=box (M/8-m/8) * ({t with a:=k}:StepKey).token A M := by
   unfold allowanceStep token allowance
   let a:=A*(t.r-1)
   have hv: A*t.r=a+A := by dsimp only [a]; rw [← Nat.mul_succ]; congr 1; omega
   dsimp only
   rw [budget_gap h,hv,← add_assoc,boxP (2*k+2*t.u+a) A]; change _ * box (2*k+2*t.u+a) = _
   rw [mul_assoc (dry _) (box _*box _) (dry A),mul_assoc (box _),unify,mul_one]; ring

lemma adjust (a k v) :
    salary a k * box (2*k+v) = dry (distn a k)*box (2*a+v) := by
   unfold salary distn; split
   · next h=>
      rw [show k-a=0 by omega,add_zero,← boxP]
      let d:=a-k
      have hh : 2*a+v=d+(d+(2*k+v)) := by dsimp [d]; omega
      rw [hh,boxP d (d+(2*k+v)),← mul_assoc,reunite,one_mul]
   · next h=>
      rw [show a-k=0 by omega,zero_add]
      let d:=k-a
      change dry d^3*_=dry d*_
      have hs : 2*k+v=d+d+(2*a+v):=by dsimp [d]; omega
      rw [hs,boxP,boxP]; rw [show dry d^3*(box d * box d * box (2*a+v))=
        dry d*box (2*a+v)*(dry d*box d)*(dry d*box d) from by ring,reunite]; ring

lemma divide {m M A} {k d} (h:m≤M) (he:M-m ≤ d+distn t.a k+1) (hp:1≤d) (hr:0<t.r) :
    salary t.a k*t.allowanceStep A m k ≤
       t.token A M * box (2*d) * dry (distn t.a k/2) := by
   rw [transfer t A _ h hr]
   have hz := adjust t.a k (2*t.u+A*t.r)
   simp only [← add_assoc] at hz
   let e:=distn t.a k
   change salary _ _ *_ ≤ t.token A M * box (2*d)*dry (e/2)
   calc
     _ = t.token A M * (box (M/8-m/8)*dry e) := by
       unfold token allowance
       dsimp only
       unfold e
       have he := congrArg (fun x=> (dry (M/8)*box (M/8-m/8)*dry A)*x) hz
       linear_combination he
     _ ≤ _ := by
       rw [mul_assoc]
       apply mul_le_mul_of_nonneg_left _ (t.token_p ..).le
       have he : M/8 - m/8 + e/2 ≤ 2*d + e := by dsimp [e]; omega
       have ht :=box_mono he
       rw [boxP,boxP] at ht
       let b:=box e; let c:=box (e/2)
       unfold dry
       rw [← div_eq_mul_inv,← div_eq_mul_inv, div_le_div_iff₀ (box0 _) (box0 _)]
       exact ht

lemma raw_pay {m M A} {k s} (h:m≤M) (he1:distn t.a k < s) (he:M-m≤ s+1) (hp:0<t.r) :
    box (4*distn t.a k)*t.allowanceStep A m k ≤
          t.token A M*box (8*s)*dry (distn t.a k/2) := by
    rw [transfer t A _ h hp]
    unfold token allowance
    dsimp only
    let d:=distn t.a k
    have hz : 4*d+(M/8-m/8)+(2*k+2*t.u+A*t.r)+d/2 ≤
                    8*s + (2*t.a+2*t.u+A*t.r) := by
       dsimp only [d] at *
       unfold distn at *
       omega
    have ht:= box_mono hz
    rw [boxP _ (d/2),boxP _ (2*k+2*t.u+A*t.r),boxP _ (2*t.a+2*t.u+A*t.r),
             boxP (4*d)] at ht
    have hk:=mul_le_mul_of_nonneg_right ht (show 0≤dry (d/2) from (dry0 _).le)
    have hh : box (4*d)*box (M/8-m/8) * box (2*k+2*t.u+A*t.r) ≤
       box (8*s)*box (2*t.a+2*t.u+A*t.r)*dry (d/2) := by
        simpa only [mul_assoc,unify,mul_one] using hk
    have he:=mul_le_mul_of_nonneg_right hh (mul_nonneg (dry0 (M/8)).le (dry0 A).le)
    unfold d at he; linear_combination he

end StepKey

/-- coefficient remainders when summing all scale offsets/slack levels -/
lemma breeze_charge (s d : ℕ) (h : d≤ s) :
    box (8*s)* dry (18*s) ≤ dry (8*d)*dry s := by
   rw [show 18*s=8*s+10*s by omega,dryP,← mul_assoc, unify,one_mul,← dryP]
   exact dry_mono (by omega)

end
end ExactDerandomization.Est

end

section

namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

namespace Stair

variable (s : Stair)
lemma length_pos : 0< s.L:= by unfold L; omega

lemma wide_nn : 0 ≤ s.wide := (s.key.token_p ..).le
lemma theta_nn (m k) : 0 ≤ s.theta m k := (StepKey.allow_p ..).le
lemma reach_le (k i) : s.reach k i≤ s.M - s.cut k := by
   unfold reach; omega
lemma reach_M (k i) : s.reach k i ≤ s.M := Nat.sub_le _ _
lemma reach_loss (k i) : s.M-s.reach k i ≤ s.gap i+s.cut k := by unfold reach; omega

lemma precision (h : 0 < s.key.r) (k i) :
    salary s.key.a k*s.theta (s.reach k i) k ≤
       s.wide*box (2*s.gap i)*lull s.key.a k := by
   apply s.key.divide (s.reach_M k i) _ (gapD_pos ..) h
   simpa only [gap,cut,← add_assoc] using s.reach_loss k i

lemma cheap {m k i} (he:m< s.reach k i) :
    s.gap i ≤ s.slack m ∧ s.cut k ≤ s.slack m ∧ m+1< s.M := by
  have hh : 1 ≤ s.gap i:= gapD_pos ..
  unfold reach at he
  unfold slack; omega

lemma pegged {m k i} (h:0< s.key.r) (he:m< s.reach k i) {x} (hx:x=m ∨ x=m+1) :
    box (4*distn s.key.a k)*s.theta x k ≤
       s.wide*box (8*s.slack m)*lull s.key.a k := by
   obtain ⟨hc,hd,hm⟩:=s.cheap he
   apply s.key.raw_pay (by omega)
   · unfold cut at hd; omega
   · unfold slack; omega
   exact h

lemma slack_plan (i k) :
    ∑ j∈range (s.reach k i),dry (s.slack j) ≤2 := by
   rw [← sum_image (f:=dry)]
   · apply thinSum
   intro a ha b hb h; unfold slack at h
   replace ha:=mem_range.1 ha; replace hb:=mem_range.1 hb
   have he: a+1< s.M:=(s.cheap ha).2.2
   have hz: b+1< s.M:=(s.cheap hb).2.2
   omega

end Stair
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

variable {n : ℕ} [Fact n.Prime]
lemma rel_nn {x d : ℝ} (h:0≤d) : 0≤ rel x d := by unfold rel; positivity
lemma toll_nn {b x d} (h:0≤d) : 0≤toll b x d := by unfold toll; split; exact rel_nn h; positivity
lemma rel_tip {x d:ℝ} (h:0≤d) : rel x d≤ |x| := by
   apply le_trans (min_le_right ..)
   rw [div_le_iff₀ (by linarith)]
   nlinarith [abs_nonneg x]
lemma toll_tip {b x d} (h:0≤d) : toll b x d≤|x| := by unfold toll; split; exact rel_tip h; rfl
lemma rel_subadd {x y d : ℝ} (h:0≤d) : rel (x+y) d ≤ rel x d+rel y d := by
   obtain h0:0<1+d:=by linarith
   unfold rel
   have hx : 0≤|x|/(1+d):=by positivity
   have hy : 0≤|y|/(1+d):=by positivity
   have hh := div_le_div_of_nonneg_right (abs_add_le x y) h0.le
   rw [add_div] at hh; grind
lemma toll_add {b x y d} (h:0≤d) : toll b (x+y) d≤toll b x d+toll b y d := by
   cases b
   · exact abs_add_le _ _
   exact rel_subadd h
lemma toll_minus (b) (x d:ℝ) : toll b (-x) d=toll b x d := by simp [toll,rel]
lemma toll_sum {d : ℝ} {α : Type} (S : Finset α) (b : Bool) (h : 0≤d) (f : α→ℝ) :
   toll b (∑ i∈S,f i) d≤∑ i∈S,toll b (f i) d := by
   classical
   induction S using Finset.induction_on with
   | empty=>simp [toll,rel]
   | @insert i S hi ih=>
     rw [sum_insert hi,sum_insert hi]; exact le_trans (toll_add h) (add_le_add_right ih _)

namespace Line

variable (f : Line n)
lemma runoff (s : Stair) (d:Axis) (k i : ℕ) (hi:f.seq 0=fun _ _ _=>0)
   (u x y) :
   ∑ m∈range (s.yoke k i),f.pick s d m u x y=
       f.weatherR s d k i u x y+d.fm (f.seq (s.yoke k i)) x y := by
   have he (t) : ∑ m∈ range t,f.pick s d m u x y=
       ∑ m∈range t,f.wear s d m u x y+d.fm (f.seq t) x y := by
     induction t with
     | zero=> rw [hi]; simp only [range_zero,sum_empty,zero_add]
              simp [Axis.fm, Env.cond,av_zero]
     | succ t ih=>
       rw [sum_range_succ,sum_range_succ,ih,wear]
       have hm : d.fm (f.shake t) x y=d.fm (f.seq (t+1)) x y-d.fm (f.seq t) x y:=d.fmean_sub ..
       unfold Axis.fluke
       rw [hm]; unfold pick; ring
   exact he _

lemma Due.enlarge {s : Stair} {k d D b c c'} {f:Line n} (h:Due s k d D b c f)
     (he:c ≤ c') : Due s k d D b c' f := by
   refine ⟨h.pos.trans he,h.eve,fun m e=>(h.accuracy _ e).trans ?_,
      fun m e=>(h.progress _ e).trans ?_⟩
   · exact mul_le_mul_of_nonneg_right
       (mul_le_mul_of_nonneg_right he (paypos ..).le) (s.theta_nn ..)
   exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right he (box0 _).le)
                 (add_nonneg (s.theta_nn ..) (s.theta_nn ..))

lemma winning {s k d D b c} (h : Due s k d D b c f) (hr : 0< s.key.r) (i) :
   d.ton (n:=n) (w:=0)
        (fun _ x y=>toll b (d.fm (f.seq (s.reach k i)) x y-f.account x y) (D x y)) ≤
            c * s.wide * liftB 2 s.L i * lull s.key.a k := by
   apply (h.accuracy _ (s.reach_le k i)).trans
   have he := mul_le_mul_of_nonneg_left (s.precision hr k i) h.pos
   unfold liftB; unfold Stair.gap at he; linarith

lemma foggy {s k d D b c} (h : Due s k d D b c f) (hw:Wind 18 s.lam) (hr:0< s.key.r)
    (i) :
    d.ton (f.weatherR s d k (i+1)) ≤ 4*c*s.wide*decay s.L i*lull s.key.a k := by
   unfold weatherR
   apply le_trans (d.tseries (fun m=>f.wear s d m) _)
   let C:=2*c*s.wide *decay s.L i*lull s.key.a k
   have h0:=h.pos
   let u:=lull s.key.a k
   have hu : 0≤u:=(dry0 _).le
   have heC:0≤ C := by
     have :=s.wide_nn
     change 0≤2*c*s.wide*dry _*u; have hv:0≤dry (8*gapD s.L i):= (dry0 _).le
     positivity
   have he (m) (e:m< s.reach k i) :
      d.ton (f.wear s d m) ≤ C*dry (s.slack m) := by
     obtain ⟨h1,h2,h3⟩:= s.cheap e
     let r:=s.slack m
     have hs : 0 < r:=lt_of_lt_of_le (gapD_pos ..) h1
     apply (d.windF hw hs _).trans
     have hf:=h.progress _ (le_trans (show m+1 ≤ s.reach k i from e) (s.reach_le ..))
     have ht:=s.pegged (k:=k) hr e (Or.inl rfl)
     have hx:=s.pegged (k:=k) hr e (Or.inr (Eq.refl (m+1)))
     have ha : d.ton (f.shake m) ≤ 2*c*(s.wide*box (8*r)*lull s.key.a k) := by
        apply hf.trans
        rw [mul_assoc c,mul_add (box _)]
        linarith [mul_le_mul_of_nonneg_left (add_le_add ht hx) h0]
     let K:= 2*c*s.wide*lull s.key.a k
     have hz:=mul_le_mul_of_nonneg_left ha (dry0 (18*r)).le
     have hj : 0 ≤ K := mul_nonneg (mul_nonneg (by positivity) s.wide_nn) hu
     have h' : box (8*r)*dry (18*r) ≤ decay s.L i*dry r:= breeze_charge r (s.gap i) h1
     have hy:=mul_le_mul_of_nonneg_left h' hj
     apply hz.trans
     unfold K at hy; unfold C; change _ ≤ _ * dry r
     linarith
   change ∑ x∈range (s.reach k i),_ ≤ _
   apply le_trans (sum_le_sum (fun j (hj:j∈range (s.reach k i))=> he j (mem_range.1 hj)))
   rw [←mul_sum]
   have hx := s.slack_plan i k
   apply le_trans (mul_le_mul_of_nonneg_left hx heC)
   exact le_of_eq (by dsimp [C] <;> ring)

end Line
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

variable {n : ℕ} [Fact n.Prime]

lemma opposing (d:Axis) (f g : Pics n) :
    d.ton (fun s i j=> f s i j-g s i j)=d.ton (fun s i j=> g s i j-f s i j) := by
   rw [← d.ton_subnorm, ← d.ton_subnorm (f:=fun s i j=> g s i j-f s i j)]
   congr! 2
   ext; rw [abs_sub_comm]
lemma joint (d : Axis) (f g a : Pics n) :
    d.ton (fun s i j=> f s i j-g s i j) ≤ d.ton (fun s i j=>a s i j-f s i j)+
                        d.ton (fun s i j=>a s i j-g s i j) := by
   rw [opposing d a f]
   have he := d.tplus (fun s i j=> f s i j-a s i j) (fun s i j=> a s i j-g s i j)
   simp only [sub_add_sub_cancel] at he; exact he

namespace Line

/-- Build unscaled strand, including a column rank or vector mean, from
ordinary discrepancy of its full estimates to true pre-mean inputs. -/
lemma plain {s : Stair} {f:Line n} {d : Axis} {D b c}
    (h:0 ≤ c) {g:Pics n} (hd:∀ i∈d.S,∀ j∈d.S,0≤D i j)
    (hs:f.seq 0 = fun _ _ _=>0) (ht:∀ i∈d.S,∀ j∈d.S,d.fm g i j=f.account i j)
    (he:∀ m ≤ s.M-s.cut s.key.a,d.ton (fun u i j=>g u i j-f.seq m u i j) ≤
                  c*s.theta m s.key.a) : Due s s.key.a d D b c f := by
   let k:=s.key.a
   refine ⟨h,hs,fun m hm=>?_,fun m hm=>?_⟩
   · let w:Pics n:=fun u i j=>f.seq m u i j-g u i j
     have hh := he _ hm
     have hg (u:Pool n) (i j) (hi:i∈src d.S d.u u) (hj:j∈dst d.S d.a u) :
        |toll b (d.fm (f.seq m) i j-f.account i j) (D i j)| ≤ |d.fm w i j| := by
          have hx := hd i (mem_filter.1 hi).1 j (mem_filter.1 hj).1
          rw [← ht i (mem_filter.1 hi).1 j (mem_filter.1 hj).1, show d.fm w i j=_ from d.fmean_sub ..,abs_of_nonneg (toll_nn hx)]
          exact toll_tip hx
     have hw := d.torder hg
     refine hw.trans ?_
     rw [d.ton_subnorm (f:=fun s i j=> d.fm w i j)]
     apply (d.fnorm w).trans
     unfold w
     rw [opposing]
     simpa [salary,box] using hh
   · have ht1:= joint d (f.seq (m+1)) (f.seq m) g
     apply ht1.trans
     have h1:= he (m+1) hm; have h2:=he m (by omega)
     simp only [distn,Nat.sub_self,Nat.zero_add,Nat.mul_zero,box,pow_zero,mul_one]
     linarith

end Line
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

lemma coupling {s d b c} (h:Owes s d b c f) (i u x y) :
    f.prefixR s d i u x y=f.central s d i x y+f.smoke s d i u x y := by
  unfold prefixR central smoke
  have hx := sum_congr (s₁:=f.rays) rfl fun j hj=>
                        (f.lines j).runoff s d j.1 i (h.due j hj).eve u x y
  rw [sum_add_distrib] at hx; rw [hx]; ring

lemma protocol {s : Stair} {c : ℝ} : 0 ≤ contract s c :=
   mul_nonneg (by positivity) (s.wide_nn)

lemma fumes {s d b c} (h:Owes s d b c f) (i : ℕ) :
    d.ton (f.smoke s d (i+1)) ≤ contract s c*decay s.L i := by
   apply le_trans (d.tseries (fun j=> (f.lines j).weatherR s d j.1 (i+1)) _)
   apply le_trans (sum_le_sum (fun j hj=>(f.lines j).foggy (h.due j hj) h.breeze h.on i))
   rw [← mul_sum]
   have hp:= s.wide_nn; have hc:0 ≤ c:= le_trans zero_le_one h.coef
   have hs : 0≤ decay s.L i:=(dry0 _).le
   apply le_trans (mul_le_mul_of_nonneg_left h.heat (by positivity))
   exact le_of_eq (by unfold contract; ring)

lemma pink {s d b c} (h:Owes s d b c f) (i : ℕ) :
    d.ton (n:=n) (w:=0) (fun _=>f.picture s d b i) ≤ contract s c*liftB 2 s.L i := by
   let p (j:Ray) : Mat:= fun x y=> d.fm ((f.lines j).seq (s.reach j.1 i)) x y-
                                         (f.lines j).account x y
   let m (j:Ray) : Pics n:= fun _ x y=> toll b (p j x y) (f.lamp x y)
   let v : Pics n := fun u x y=> ∑ j∈f.rays,m j u x y
   let z : Pics n:= fun _ x y=> |f.tail x y|
   have he (u:Pool n) (x y:ℕ) (hx:x∈ src d.S d.u u) (hy:y∈dst d.S d.a u) :
      |f.picture s d b i x y|≤ v u x y+z u x y := by
       have hl := h.positive x (mem_filter.1 hx).1 y (mem_filter.1 hy).1
       have hz : f.central s d (i+1) x y - f.lamp x y =
                       ∑ j∈f.rays,p j x y+ -(f.tail x y) := by
          simp only [central,first,p,tail,sum_sub_distrib,show i+1≠0 by omega, ↓reduceIte,
            Stair.yoke]
          ring
       unfold picture; rw [abs_of_nonneg (toll_nn hl),hz]
       apply (toll_add hl).trans
       refine add_le_add (toll_sum _ _ hl _) (by rw [toll_minus]; exact toll_tip hl)
   have hs := d.torder he
   apply hs.trans
   apply (d.tplus v z).trans
   have h1 : d.ton z ≤ c*s.wide := by
      unfold z; rw [d.ton_subnorm]; exact h.gone
   let u:=liftB 2 s.L i
   have h0 := h.coef; have hp:=s.wide_nn
   have hu:1 ≤ u:=lift_one ..
   have h2 : d.ton v ≤ c^2*s.wide*u := by
      apply le_trans (d.tseries m _)
      apply le_trans (sum_le_sum (fun j hj=> show d.ton (m j) ≤ c*s.wide*u*lull s.key.a j.1 from
                          (f.lines j).winning (h.due j hj) h.on i))
      rw [← mul_sum]
      apply le_trans (mul_le_mul_of_nonneg_left h.heat (by positivity))
      exact le_of_eq (by ring)
   unfold contract; change _ ≤ _ * u
   have hh : c*s.wide ≤ c^2*s.wide*u :=
       le_trans (mul_le_mul_of_nonneg_right (by nlinarith : c ≤ c^2) hp)
                  (by nlinarith [show 0 ≤ c^2*s.wide from by positivity])
   have hk : 0 ≤ c^2*s.wide*u := by positivity
   linarith

lemma tip_noise {s d b c} (h:Owes s d b c f) (i u) {x y}
   (hx:x∈d.S) (hy:y∈d.S) :
   toll b (f.prefixR s d (i+1) u x y-f.lamp x y) (f.lamp x y) ≤
            f.picture s d b i x y + |f.smoke s d (i+1) u x y| := by
   rw [f.coupling h,show f.central s d (i+1) x y+ f.smoke s d (i+1) u x y-f.lamp x y=
           f.central s d (i+1) x y-f.lamp x y+ f.smoke s d (i+1) u x y by ring]
   have he := h.positive _ hx _ hy
   exact (toll_add he).trans (add_le_add_right (toll_tip he) _)

end Flame
end
end ExactDerandomization.Est

end

section

namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset
set_option synthInstance.maxSize 4096

variable {n : ℕ} [Fact n.Prime]

namespace Axis
variable (d : Axis)
lemma diagh {f : Paint n} (x y : ℕ) :
    (d.narrowed 0).fm (core f) x y=ridge (d.vm f) x y := by
   have he (p : ℕ) :
      pct n d.u * (pct n 0) * Env.cond d.u 0 (x:ZMod n) (p:ZMod n) (w:=0)
                       (fun s=>f s x) =
          av (fun s:Pool n=> if hit d.u (x:ZMod n) s.1 then f s x else 0) := by
       rw [← Env.two_cond]; simp only [Env.mask,allhit,and_true]
   by_cases ht:x=y
   · simp only [fm,core,vm,ridge,ht,ite_true, if_true]
     subst y
     apply mul_left_cancel₀ (mul_pos (pct_pos (NeZero.pos n) d.u) (pct_pos (NeZero.pos n) 0)).ne'
     simpa only [Nat.cast_zero] using Eq.trans (he x) (he 0).symm
   · simp only [fm,core,ridge,ht,ite_false, if_false]
     unfold Env.cond; rw [av_zero]

lemma diagonal (f : Paint n) :
    (d.narrowed 0).ton (core f)=d.von f := by
   conv_lhs=> rw [← four_fourth ((d.narrowed 0).tn0 _),ton_four]
   conv_rhs=> rw [← four_fourth (d.vn0 _),von_four]
   congr 1; rw [ti_apply,vi_apply]; dsimp only [narrowed]
   congr 1
   apply congrArg av; ext s
   apply sum_congr rfl; intro i hi
   have hg:i∈dst d.S 0 s:=mem_filter.2 ⟨(mem_filter.1 hi).1,allhit ..⟩
   rw [sum_eq_single i]
   · simp [core,ridge]
   · intro j hj ht
     simp only [core,ridge,Ne.symm ht,↓reduceIte] <;> norm_num
   simp [hg]

lemma vproject (f : Pics n) :
    d.von (diagP f) ≤ (d.narrowed 0).ton f := by
   apply (d.vm_le ((d.narrowed 0).tn0 f)).2
   rw [ton_four]; apply d.vi_mono
   intro s x hx
   have ht : x∈dst d.S 0 s:= mem_filter.2 ⟨(mem_filter.1 hx).1,allhit ..⟩
   exact single_le_sum (f:=fun j=> f s x j^4) (fun _ _=>by positivity) ht

lemma boundsC (s v u i) : in01 (d.color (n:=n) s v u i) := by
    unfold color; split; exact unit_mem _
    unfold in01; norm_num

/- the group 1 slack answer of a vector flame. -/
lemma drawn {s : Stair} {v:Flame n} {c : ℝ} (h : v.Owes s (d.narrowed 0) false c)
    {f : Vec} (hf:∀ x∈d.S,in01 (f x)) (he:∀ x∈d.S,v.lamp x x=f x) :
    d.von (fun u i=>d.color s v u i-f i) ≤ 6*Flame.contract s c := by
   let b := d.narrowed 0
   let i:=s.L-1
   have hs : i+1=s.L := by have :=s.length_pos; dsimp only [i]; omega
   let P : Pics n := fun _=> v.picture s b false i
   let q:=v.smoke s b (i+1)
   let t : Pics n := fun u x y=> P u x y+|q u x y|
   have hp : d.von (fun u i=>d.color s v u i-f i)≤d.von (diagP t) := by
     apply d.vorder
     intro u x hx
     have he1 := (mem_filter.1 hx).1
     have hu:=v.tip_noise h i u he1 he1; change |_ - v.lamp x x|≤ t u x x at hu
     change |d.color s v u x-f x|≤ t u x x
     have hh := hf x he1
     have hv : smooth (f x)=f x := by
        unfold smooth in01 at *; grind
     unfold color; rw [ite_eq_left hx]
     refine le_trans (b:=|v.prefixR s b (i+1) u x x - f x|) ?_ ?_
     · rw [hs]
       conv_lhs=> rhs; rw [← hv]
       have hg := unit_ic.lip (f x) (v.prefixR s b s.L u x x)
       rwa [one_mul] at hg
     simpa only [he x he1] using hu
   apply (hp.trans (d.vproject _)).trans
   apply (b.tplus P (fun u x y=> |q u x y|)).trans
   rw [b.ton_subnorm]
   have ht:=v.pink h i; have hz:=v.fumes h i
   let k:=Flame.contract s c
   change b.ton P ≤ k* liftB _ _ _ at ht
   change b.ton q≤ k*_ at hz
   have hl : liftB 2 s.L i=4 := by unfold liftB i; rw [gap_end]; norm_num [box]
   have hh : decay s.L i≤1:=dry_one _
   rw [hl] at ht
   have hkp :0≤k:=Flame.protocol
   change _≤6*k
   nlinarith

end Axis
end
end ExactDerandomization.Est

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorOperations
attribute [-instance] _root_.OAI.ExactDerandomization.Grain.Print.instSubsingletonSaltOfNatNat
attribute [-simp] _root_.OAI.ExactDerandomization.SiteX.Line.rolfe _root_.OAI.ExactDerandomization.SiteX.Line.rolff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Error bounds for products, rank queries, and transported estimator values.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! Bounded row atoms in the common environment. -/
set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie Buf At Finset

variable {n : ℕ} [Fact n.Prime]
lemma upper_flip {k l : ℕ} (h:l≤k) (N) :
   scaleM N k = ratioN k l^4*scaleM N l := by
   unfold ratioN
   rw [← swell h]
   unfold scaleM
   obtain hn|hn:=Nat.eq_zero_or_pos N
   · simp [hn]
   have hK := (rate_pos k).ne'; have hL := (rate_pos l).ne'
   field_simp

lemma Tile.extend {d : Axis} {K L : ℝ} {u p} {f:Pics n} (h:Tile d K u f) (he:K≤L)
    (hp:u≤p) : Tile d L p f :=
       ⟨fun x i j=> ⟨(h.cap x i j).1,(h.cap x i j).2.trans he⟩,h.falls,
         fun s x S=> (h.rows s x S).trans hp⟩

namespace Axis
variable (d : Axis)

lemma vsmall (u : ℕ) (h:u≤d.u) (f : Paint n) :
    d.von f ≤ ratioN d.u u * (d.startd u).von f := by
   let c:=ratioN d.u u
   have ht : 0 ≤ c:= (box0 _).le
   change _ ≤ c*_
   apply (d.vm_le (mul_nonneg ht ((d.startd u).vn0 _))).2
   rw [mul_pow,Axis.von_four,d.vi_apply,vi_apply,upper_flip h _]
   rw [mul_assoc]
   refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (av_mono ?_) (scaleM_nn ..)) (by positivity)
   intro i; apply sum_le_sum_of_subset_of_nonneg (fun j hj=>?_) (fun j _ _=>by positivity)
   obtain ⟨he,hj⟩ := mem_filter.1 hj; exact mem_filter.2 ⟨he,contained _ u h hj⟩

lemma tperm (e:Equiv.Perm (Pool n)) (f : Pics n) :
   d.ti f=scaleM d.N d.u * av (fun s=>∑ i∈src d.S d.u (e s),
                              ∑ j∈dst d.S d.a (e s), f (e s) i j) := by
   rw [ti_apply]
   congr 1; exact (av_perm e (fun s=>∑ i∈src d.S d.u s,∑ j∈dst d.S d.a s,f s i j)).symm

lemma vperm (e:Equiv.Perm (Pool n)) (f : Paint n) :
   d.vi f=scaleM d.N d.u * av (fun s=>∑ i∈src d.S d.u (e s),f (e s) i) := by
   rw [vi_apply]; congr 1; exact (av_perm e _).symm

lemma tvh {p : Paint n} (h:2^d.u ≤ n) (he:d.S.card≤d.N)
    (hv:∀ u x,in01 (p u x)) : d.von p≤ 2 := by
   apply (d.vm_le (by norm_num)).2
   refine le_trans ?_ (by norm_num : (16:ℝ) ≤ (2:ℝ)^4)
   apply le_trans _ (vi_one (n:=n) (w:=0) d h he)
   apply d.vi_mono; intro s i hi
   exact le_trans (pow_le_pow_left₀ (hv s i).1 (hv s i).2 4) (by norm_num)

end Axis

namespace Builder
variable {d : Axis} (f : Builder d)

lemma tiling {C v} (g:Block n) (hb: TS f.tau C v) (ht:0<f.tau) (b : Bool) :
    Tile d (C^3) f.p.K (f.coins g v b) := by
    refine ⟨fun s i j=>?_,fun s i j e=>(Grid.pre_support _ _ hb ht _ _ e),
                       fun s x S=>(f.sess s).pre_count (g s) hb ht x S⟩
    unfold coins Grid.pre; split
    · exact ⟨hb.nn ..,hb.rootub ..⟩
    have he:0≤C^3:=pow_nonneg (by linarith [hb.start.one]) _
    norm_num [fourth,he]
lemma tiling_out {C v} (g:Block n) (hb:TS f.tau C v) (ht:0<f.tau)
    (b : Bool) (w : Paint n) (h : ∀ s i,in01 (w s i)) :
    Tile d (C^3) f.p.K (f.wrapped g v b w) := by
   have he:= f.tiling g hb ht b
   have hh (s i j) : f.wrapped g v b w s i j≠0 → f.coins g v b s i j≠0 :=
      fun e hi=> e (show f.coins g v b s i j*_ *_=0 from by rw [hi]; ring)
   refine ⟨fun s i j=>?_,fun s i j e=>he.falls s i j (hh s i j e),fun s i S=>le_trans
      (card_le_card ?_) (he.rows s i S)⟩
   · obtain ⟨h1,h2⟩:=he.cap s i j
     let a:=f.coins g v b s i j
     let c:=(f.sess s).incG (g s) j
     let r:=w (crossP s) j
     change 0≤a*c*r ∧ fourth (a*c*r)≤_
     have hh:in01 c:= Grid.incG_bounds ..
     have hv:in01 r:=h _ _
     obtain ⟨hs1,hs2⟩:=hh; obtain ⟨hx1,hx2⟩:=hv
     have hA:0≤a:=h1
     refine ⟨by positivity,(fourth_mono (b:=a) ?_).trans h2⟩
     have he : a*c≤a:=by nlinarith
     nlinarith [show 0≤a*c by positivity]
   intro x hi
   exact mem_filter.mpr ⟨(mem_filter.1 hi).1,hh s i x (mem_filter.1 hi).2⟩

end Builder

end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

variable {n : ℕ} [Fact n.Prime]

lemma spins {k : ℕ} (h : 2^k≤n) : in01 (peeler n k) :=
   ⟨(div_pos (rate_pos _) (pct_pos (NeZero.pos _) _)).le,
     (div_le_one (pct_pos (NeZero.pos _) _)).mpr (pct_bounds h).1⟩

lemma slots (b : ℝ) (h:0≤b) {K : ℕ} (S : Domain) (f : ℕ→ℝ)
    (hr:(S.filter fun i=> f i≠0).card≤ K) :
    ∑ j∈S,(if f j≠0 then b else 0)≤K*b := by
   rw [←sum_filter]
   simp only [sum_const,nsmul_eq_mul]
   exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) h

end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

variable {n : ℕ} [Fact n.Prime]

namespace Axis
variable (d:Axis)

lemma marginalization (k : ℕ) (p : Channel n→Channel n→ℝ) (v : Channel n→ℝ)
    (x y z : ZMod n) :
      @Env.cond n 0 _ d.u d.a x y
        (fun s=> if hit k z s.2.2.1 then p s.1 s.2.2.1*v s.2.1 else 0) =
          pct n k * atP d.u x (fun s=> atP k z (p s)) * atP d.a y v := by
   let H (a : pc n d.u) := openP d.u x a
   let V (b : pc n d.a) := openP d.a y b
   have he (s t : Channel n) :
     av (fun c: Channel n=> if hit k z c then p s c*v t else 0) =
          pct n k * (atP k z (p s)*v t) := by
       rw [conditionP]
       unfold atP; rw [av_mulc]
   let w : ℝ:= av (fun a=>av (fun b=>av (fun c:Channel n=> if hit k z c then p (H a) c*v (V b) else 0)))
   refine Eq.trans (b:=w) ?_ ?_
   · unfold Env.cond w
     simp only [Env.outward]
     rw [av_prod]
     congr 1
     funext a
     rw [av_prod]
     congr 1
     funext b
     rw [av_prod]
     congr 1
     funext c
     exact av_const (α := Salt 0) _
   unfold w
   simp_rw [he,av_cmul]
   unfold atP
   rw [av_mulc]; dsimp only [H,V] <;> ring

set_option maxHeartbeats 500000 in
lemma through_mean (k) (f g : Pics n) {i x y}
    (hx:x∈d.S) (hy:y∈d.S) (hi:i∈d.S)
    (hp:(d.deckX k).BothPin f) (hv:(d.startd k).SinglePin g) :
   d.fm (through k i f g) x y =
     pct n k * (d.deckX k).fm f x i * (d.startd k).fm g i y := by
   obtain ⟨p,hp⟩:=hp x hx i hi
   obtain ⟨v,hv⟩:=hv i hi y hy
   let F :Pics n:=fun s _ _=> p s.1 s.2.1
   let G :Pics n:=fun s _ _=> v s.2.1
   have he : d.fm (through k i f g) x y=d.fm (through k i F G) x y := by
       apply d.eqfm; intro s hs ht
       unfold through; split
       · next eh=>
         exact congrArg₂ (·*·) (hp (leftP s) ⟨hs,eh⟩) (hv (rightP s) ⟨eh,ht⟩)
       rfl
   have heL : (deckX d k).fm f x i = (deckX d k).fm F x i :=
      (deckX d k).eqfm fun s hx hj=>hp s ⟨hx,hj⟩
   have heG : (startd d k).fm g i y = (startd d k).fm G i y :=
      (startd d k).eqfm fun s hx hj=>hv s ⟨hx,hj⟩
   rw [he,heL,heG]
   change Env.cond d.u d.a (x:ZMod n) (y:ZMod n) (w:=0) _=_
   have hh := d.marginalization k p v (x:ZMod n) (y:ZMod n) (i:ZMod n)
   have hl : (d.deckX k).fm F x i =
       atP d.u (x:ZMod n) (fun s=>atP k (i:ZMod n) (p s)):=panel_const _ _ _ _ _
   have hr : (d.startd k).fm G i y=atP d.a (y:ZMod n) v:= by
       unfold fm Env.cond G atP; simp only [av_prod,av_const,Env.outward,startd]
   rw [hl,hr]
   exact hh

lemma pass_id (k) (f g :Pics n) (hp:(deckX d k).BothPin f) (hg:(startd d k).SinglePin g)
    {x y} (hx:x∈d.S) (hy:y∈d.S) :
    d.fm (d.pass k f g) x y=rate k * mm d.S ((deckX d k).fm f) ((d.startd k).fm g) x y := by
   let P :Pics n:=fun s x y=>∑ i∈d.S,through k i f g s x y
   have he : d.pass k f g=fun s x y=> peeler n k * P s x y := by
      ext s x y
      unfold pass midpoint dst retain P; rw [sum_filter]
      rfl
   have hp0 : d.fm P x y= ∑ i∈d.S,d.fm (through k i f g) x y := by
      unfold fm Env.cond P; rw [av_sum]
   rw [he,d.fscalar, hp0]
   have he := sum_congr (s₁:=d.S) rfl (fun i hi=> d.through_mean k f g hx hy hi hp hg)
   rw [he]; unfold mm
   rw [mul_sum,mul_sum]
   apply sum_congr rfl; intro i hi
   unfold peeler
   field_simp [(pct_pos (NeZero.pos n) k).ne']

end Axis

/- exact atoms directly inserted by Ask into canonical Panel. -/
namespace bed

lemma truth {q} {f : ℝ→ℝ} {col} (N) (h:Ask.Valid q col n)
    (hf:∀ x≤q.z,f x=0) (x y) (hx:x∈q.S) (hy:y∈q.S) :
    ((dfix q N).narrowed q.t).fm (pat (n:=n) q f col) x y =f (q.d x y)*col y := by
   apply Eq.trans (b:=q.two (n:=n) x y (fun s t=>q.atomTrue f col s t x y))
                 (panel_const _ _ _ _ _) (q.normalized_mean h hx hy hf)
lemma twopin (q) (f : ℝ→ℝ) (col N a) :
    ((dfix q N).narrowed a).BothPin (pat (n:=n) q f col) :=
     fun i _ j _=> ⟨fun x y=> q.atomTrue f col x y i j,fun _ _=>rfl⟩

end bed
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

variable {n : ℕ} [Fact n.Prime]

lemma raid_id {M} (h:0<M) (hh:M<n) (i x : ℕ) (k) (s:Channel n) :
    hit k (x:ZMod n) (replica M i s) ↔ hit k (↑(radix M x i):ZMod n) s := by
   have hs : (M:ZMod n)≠0:=by
      intro he
      have hh:=congrArg ZMod.val he
      rw [ZMod.val_natCast] at hh
      simp only [ZMod.val_zero,Nat.mod_eq_of_lt ‹M<n›] at hh; omega
   unfold replica hit
   rw [dite_eq_right hs, affine_eval]
   have hq: (↑(radix M x i):ZMod n)= (i:ZMod n)+(x:ZMod n)*(M:ZMod n) := by unfold radix; push_cast <;> ring
   rw [hq]

namespace Axis
variable (d:Axis)

lemma transport {x y i j M : ℕ} (hM:0<M) (hm:M<n) (hx:x%M=i) (hy:y%M=j)
    (f : Pool n→ℝ) :
    Env.cond d.u d.a (x:ZMod n) (y:ZMod n) (fun s=> f (pane M i j s)) =
         Env.cond d.u d.a (↑(x/M):ZMod n) (↑(y/M):ZMod n) f := by
   have he (s:Pool n) : Env.mask d.u d.a (x:ZMod n) (y:ZMod n) s ↔
                        Env.mask d.u d.a (↑(x/M):ZMod n) (↑(y/M):ZMod n) (pane M i j s) := by
      unfold Env.mask
      change _↔ hit d.u (↑(x/M):ZMod n) (replica M i s.1) ∧ hit d.a _ (replica M j s.2.1)
      rw [raid_id hM hm,raid_id hM hm,show radix M (x/M) i=x from by rw [← hx]; exact Nat.mod_add_div ..,
            show radix M (y/M) j=y from by rw [←hy]; exact Nat.mod_add_div ..]
   apply mul_left_cancel₀ (mul_pos (pct_pos (NeZero.pos n) d.u) (pct_pos (NeZero.pos n) d.a)).ne'
   rw [← Env.two_cond,←Env.two_cond]
   let v (s:Pool n):= if Env.mask d.u d.a (↑(x/M):ZMod n) (↑(y/M):ZMod n) s then f s else 0
   refine Eq.trans (b:=av (fun s=>v (pane M i j s))) ?_ (av_perm (pane M i j) v)
   apply congrArg av; ext s; unfold v
   simp_rw [he]

lemma transportV {x i M:ℕ} (hM:0<M) (hm:M<n) (hx:x%M=i) (p : Paint n) :
   d.vm (vim M i p) x=d.vm p (x/M) := by
   unfold vm vim mint
   simp_rw [ite_eq_left hx]
   have hs:= @transport n _ (d.narrowed 0) x 0 i 0 M hM hm hx (Nat.zero_mod _) (fun s=> p s (x/M))
   simpa only [narrowed, Nat.zero_div,Nat.cast_zero] using hs

lemma vim_mean {M i : ℕ} {p: Paint n} (hM:0<M) (hm:M<n) (x) :
    (d.nextd M).vm (vim M i p) x=mint M i (d.vm p) x := by
   by_cases he:x%M=i
   · exact (d.transportV hM hm he p).trans (Eq.symm (show mint M i _ x=_ from ite_eq_left he))
   unfold vm vim mint; simp [he,Env.cond,av_zero]

lemma pane_vi {M i : ℕ} {p : Paint n} (hi:i<M) (hm:M<n) :
    (d.nextd M).vi (vim M i p)=d.vi p := by
   rw [vpivot,vpivot]
   dsimp only [nextd]
   rw [eval_copies]
   congr 1; apply sum_congr rfl; intro x hx
   have he (y) :
     ((d.nextd M).vm (vim M i p)) y=mint M i (d.vm p) y := vim_mean d (by omega) hm y
   simp_rw [show ({ d with S:=copyZone M d.S }:Axis)=d.nextd M from rfl]
   have hp a (h:a<M) : (d.nextd M).vm (vim M i p) (radix M x a) =
                             if a=i then d.vm p x else 0 := by rw [he,mint,(fromrad M x a h).1,(fromrad M x a h).2]
   rw [sum_eq_single i,hp i hi,ite_eq_left rfl]
   · intro j hj hz; rw [hp j (mem_range.mp hj),ite_eq_right hz]; ring
   · intro h; exact False.elim (h (mem_range.mpr hi))

lemma vim_cost {M i : ℕ} {p q : Paint n} (hi:i<M) (hm:M<n) :
   (d.nextd M).von (fun s x=>vim M i p s x-vim M i q s x) =
         d.von (fun s x=>p s x-q s x) := by
   let f:Paint n:=fun s x=> (p s x-q s x)^4
   have hs : (fun s x=> (vim M i p s x-vim M i q s x)^4) = vim M i f := by
      ext s x
      unfold vim mint; split; rfl; ring
   unfold von Meter.L; congr 1; change Axis.vi (d.nextd M) _=d.vi f
   rw [hs,d.pane_vi hi hm]

end Axis
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset
open scoped Classical

variable {n : ℕ} [Fact n.Prime]

namespace Axis
variable (d:Axis)

lemma spout_at (p q:Pics n) (K : ℕ) (u : Pool n) (y) :
    (d.spout p K (crossP u) y-d.spout q K (crossP u) y)^4 ≤
        ∑ x∈src d.S d.u u,(p u x y-q u x y)^4 := by
   let S:=src d.S d.u u
   let a:ℝ:=(Meter.Sum S).L fun x=>p u x y-q u x y
   have he (i) (hi:i∈S) : |p u i y-q u i y| ≤ a := by
      conv_lhs=>rw [← four_fourth (abs_nonneg _)]
      rw [Meter.abs4]; apply fourth_mono
      exact single_le_sum (f:=fun i=>(p u i y-q u i y)^4) (fun i _=>by positivity) hi
   have hs := rank_lip (show 0≤a from Meter.Lnn ..) (f:=fun i=>p u i y) (g:=fun i=>q u i y)
                  (K:=K) he
   conv_lhs=>rw [← Meter.abs4]
   exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hs 4) (le_of_eq (Meter.L4 ..))

lemma rank_fee (p q : Pics n) (K : ℕ) (hz : d.a≤d.u) :
    ratioN d.u d.a * (d.startd d.a).von (fun s i=>d.spout p K s i - d.spout q K s i)
       ≤ d.ton (fun s i j=>p s i j-q s i j) := by
   let u:=fun s i=>d.spout p K s i - d.spout q K s i
   let t:=fun s i j=>p s i j-q s i j
   let e:=ratioN d.u d.a
   let c:=d.startd d.a
   change e*c.von u≤d.ton t
   have hc:0≤e := (box0 _).le
   conv_lhs=>rw [← four_fourth (mul_nonneg hc (c.vn0 u))]
   conv_rhs=>rw [← four_fourth (d.tn0 t)]
   apply fourth_mono
   rw [d.ton_four,mul_pow,c.von_four,vperm _ crossP,ti_apply,upper_flip hz d.N, mul_assoc]
   refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (av_mono ?_) (scaleM_nn ..))
                (pow_nonneg hc _)
   intro s
   dsimp only
   rw [sum_comm]
   change ∑ y∈dst d.S d.a s,_ ≤ _
   apply sum_le_sum; intro y hy
   exact d.spout_at p q ..

lemma vm_two (p : Channel n→Channel n→ℝ) (i:ℕ) :
   d.vm (n:=n) (fun s (_:ℕ)=>p s.1 s.2.1) i=
            atP d.u (↑i:ZMod n) (fun s=>av (fun t=>p s t)) := by
   have hz (s : Channel n) : atP 0 (0:ZMod n) (p s)=av (p s) := by
     have he:=conditionP 0 (0:ZMod n) (p s)
     simpa only [allhit,ite_true, if_true,pct_c0,one_mul] using he.symm
   unfold vm
   have he:=panel_const d.u 0 i 0 p (w:=0)
   rw [Nat.cast_zero] at he; rw [he]
   simp only [hz]

lemma expect_spout {p:Pics n} (G:Mat) (K J) (_:d.a=d.u)
    (h:∀ s,∀ x∈src d.S d.u s,∀ y∈dst d.S d.u s,p s x y=
                       mark d.S G d.u K x y s.2.1) {y:ℕ} (hy:y∈d.S) :
    d.vm (d.spout p J) y=U n d.S G d.u K J y := by
   let f (s t : Channel n):=score d.S G d.u K J y t s
   rw [d.eqvm (g:=fun s _=> f s.1 s.2.1) ?_,d.vm_two]
   · rfl
   intro s he
   change rank _ _ _ = rank _ _ _
   apply sub_eq_zero.mp
   apply abs_eq_zero.mp
   apply le_antisymm _ (abs_nonneg _)
   let q:=crossP s
   apply rank_lip (le_refl _)
   intro i hi; have hv:y∈dst d.S d.u q:=mem_filter.2 ⟨hy,he⟩
   have hh:= h q i hi y hv
   change |p q i y - mark _ _ _ _ _ _ q.2.1| ≤ _
   rw [hh]; norm_num

end Axis
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset
open scoped Classical

variable {n : ℕ} [Fact n.Prime]
lemma fourth1 : fourth (1:ℝ)=1:=by simp [fourth]
lemma fourth_interval {x:ℝ} (h:in01 x) : in01 (fourth x) :=
    ⟨fourth_nn _, le_trans (fourth_mono h.2) (le_of_eq fourth1)⟩

end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

variable {n : ℕ} [Fact n.Prime]

omit [Fact (Nat.Prime n)] in
lemma maxima (u v : ℕ→Paint n) (k s x) :
    |Maxer u k s x-Maxer v k s x| ≤ ∑ i∈range k,|u i s x-v i s x| := by
   induction k with
   | zero=>simp [Maxer]
   | succ k ih=>
     rw [show Maxer u (k+1) s x=_ from rfl, sum_range_succ]
     have he : 0≤ ∑ i∈range k, |u i s x-v i s x|:=sum_nonneg fun _ _ => abs_nonneg _
     refine maxnear (ih.trans (le_add_of_nonneg_right (abs_nonneg _))) ?_
     linarith

lemma leaders_mean (P:Stg) (g : ℝ→ℝ) (i s x) :
    Leader g i (fun j (_:Pool n)=>P.testU n j) s x=g (P.probed n i x) := by
   have hh (i) : Maxer (fun j (_:Pool n)=>P.testU n j) i s x=P.probed n i x := by
      induction i with
      | zero=>rfl
      | succ k ih=> exact congrArg (fun i=>max i (P.testU n k x)) ih
   unfold Leader; rw [hh]

namespace Axis
variable (d:Axis)
lemma v_abs (f:Paint n) : d.von (fun s i=> |f s i|)= d.von f := Meter.Labs ..
lemma leader_cost (u v : ℕ→Paint n) {C g} (he : Lip C (fun t=>fourth (g t))) (h0:0≤C)
    {r k} (h:∀ i<k,d.von (fun s x=> u i s x-v i s x) ≤r) :
    d.von (flawV (Leader g k u) (Leader g k v)) ≤ C*k*r := by
   let f:Paint n:=fun s x=> ∑ i∈range k, |u i s x-v i s x|
   have hs (s x) : |flawV (Leader g k u) (Leader g k v) s x|≤C*f s x :=
     le_trans (he _ _) (mul_le_mul_of_nonneg_left (maxima u v k s x) h0)
   apply le_trans (d.vorder (fun s x _=>hs s x))
   rw [d.vscale,abs_of_nonneg h0]
   unfold f
   apply le_trans (mul_le_mul_of_nonneg_left
       (d.vseries (fun i s x=>|u i s x-v i s x|) _) h0)
   have ht (i) (hi:i∈range k) : d.von (fun s x=> |u i s x-v i s x|) ≤ r := by
      rw [d.v_abs (fun s x=>u i s x-v i s x)]; exact h i (mem_range.1 hi)
   have hh:=mul_le_mul_of_nonneg_left (sum_le_sum ht) h0
   apply hh.trans; simp only [sum_const,nsmul_eq_mul,card_range]
   exact le_of_eq (by ring)

end Axis

namespace Axis

variable (d:Axis)

lemma fame_fee {u v p q : Paint n} {C : ℝ} (hC:0≤C) (h:∀ s i,in01 (u s i))
    (e:∀ s i,in01 (v s i)) (hp:∀ s i, |q s i| ≤ C) {k} (hk:k≤d.u) :
    d.von (fun s i=>fame u p s i-fame v q s i) ≤
       d.von (fun s i=> p s i-q s i) + C*4*ratioN d.u k*(d.startd k).von (flawV u v) := by
   let f:Paint n:=fun s i=> p s i-q s i
   let g:= flawV u v
   have H (s i) : |fame u p s i-fame v q s i| ≤ |f s i|+(C*4)* |g s i| := by
      have hu:=h s i; have hv:=e s i
      unfold fame
      have ht:= Frag.lipprod (show |u s i|≤1 from (abs_of_nonneg hu.1).le.trans hu.2)
                    (hp s i) (p:= p s i) (g:=v s i)
      have hc:= ordinary hu.1 hv.1 (fourth_interval hu).2 (fourth_interval hv).2
      unfold f g flawV
      nlinarith
   apply le_trans (d.vorder (fun s i _=>H s i))
   apply le_trans (d.vplus (fun s i=>|f s i|) (fun s i=>C*4* |g s i|))
   rw [d.v_abs,d.vscale,abs_of_nonneg (by positivity),d.v_abs]
   have hi:= d.vsmall k hk g
   change d.von f+C*4*d.von g≤d.von f+ _* (d.startd k).von g
   linarith [mul_le_mul_of_nonneg_left hi (show 0≤C*4 by positivity)]

end Axis
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

variable {n : ℕ} [Fact n.Prime]

lemma crowd (S : Domain) {p : Vec} {D : ℕ} (h:(S.filter (fun i=> p i≠0)).card≤D) :
    (∑ i∈S,p i)^4 ≤ (D:ℝ)^4*∑ i∈S,(p i)^4 := by
   let z:=(Meter.Sum S).L p
   have hz : 0≤ z:=Meter.Lnn ..
   have he : ∀ i∈S,|p i|≤z:=by
     intro i hi
     conv_lhs=>rw [← four_fourth (abs_nonneg _)]
     rw [Meter.abs4]
     apply fourth_mono
     exact single_le_sum (f:=fun i=>p i^4) (fun i _=>by positivity) hi
   calc
    _ ≤ (D*z)^4 := by
       rw [← Meter.abs4]
       apply pow_le_pow_left₀ (abs_nonneg _) _
       apply (abs_sum_le_sum_abs ..).trans
       calc ∑ i∈S, |p i| ≤ ∑ i∈S, if p i≠0 then z else 0 :=
              sum_le_sum fun i hi=>by split; exact he i hi; next h=> simp [not_not.mp h]
            _ ≤ _:= slots z hz S p h
    _ = _ := by rw [mul_pow]; rw [show z^4=∑ i∈S,p i^4 from Meter.L4 ..]

namespace Axis
variable (d:Axis)

lemma passV_id (k : ℕ) (p:Pics n) (v:Vec) (hp:(deckX d k).BothPin p)
    {x:ℕ} (hx:x∈d.S) :
   d.vm (d.passV k p (fun _=>v)) x =
        rate k * mv d.S ((deckX d k).fm p) v x := by
  let g : Pics n := fun s i _=> v i
  let a:= d.narrowed 0
  have H1: d.vm (d.passV k p (fun _=>v)) x =
              a.fm (a.pass k p g) x x := by
     rw [← show ridge (d.vm (d.passV k p (fun _=>v))) x x=d.vm (d.passV k p (fun _=>v)) x from by simp [ridge],← diagh]
     apply a.eqfm
     intro s hi hz
     unfold core ridge; rw [ite_eq_left rfl]; rfl
  have hs : a.deckX k=d.deckX k:=rfl
  have he : (a.startd k).fm g=fun i j=> v i := (a.startd k).fdet _
  rw [H1,a.pass_id k _ g _ _ hx hx, he,hs]
  · rfl
  · exact hp
  · exact fun i _ j _=> ⟨fun _=>v i,fun s _=>rfl⟩

lemma left_cost {k : ℕ} (f:Pics n) (u:Paint n) (hk:2^k ≤ n) {D}
  (h:∀ s i (S:Domain),(S.filter (fun j=> f s i j≠0)).card≤D)
  (he:∀ s i,in01 (u s i)) :
    d.von (d.passV k f u) ≤ D*(d.deckX k).ton f := by
   have hc : 0≤ (d.deckX k).ton f:=Axis.tn0 ..
   apply (d.vm_le (by positivity)).mpr
   rw [mul_pow,ton_four,← tmul]
   rw [d.vi_apply,(deckX d k).tperm leftP]
   refine mul_le_mul_of_nonneg_left (av_mono ?_) (scaleM_nn ..)
   intro s; dsimp only
   apply sum_le_sum; intro i hi
   let z:=d.midpoint k s
   let g:Vec:= fun j=>f (leftP s) i j*u (rightP s) j
   have hh : (peeler n k)^4≤1 := calc _ ≤ (1:ℝ)^4:= pow_le_pow_left₀ (spins hk).1 (spins hk).2 _
                                      _ = _:= by ring
   have hv:=crowd z (p:=g) (show (z.filter fun j=>g j≠0).card ≤ D from by
      apply le_trans (card_le_card ?_) (h (leftP s) i z)
      intro x hx; obtain ⟨h1,h2⟩:=mem_filter.1 hx
      apply mem_filter.2 ⟨h1,?_⟩
      intro h; exact h2 (by unfold g; rw [h,zero_mul]))
   change (peeler n k * ∑ j∈z,g j)^4≤ _
   rw [mul_pow,← mul_sum]
   have H (t) (h : in01 t) : t^4≤1:= by
      exact le_trans (pow_le_pow_left₀ h.1 h.2 _) (by norm_num)
   refine le_trans (le_trans (mul_le_mul_of_nonneg_right hh (by positivity)) (le_of_eq (one_mul _))) ?_
   refine hv.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity))
   intro x hx
   unfold g; rw [mul_pow]
   exact le_trans (mul_le_mul_of_nonneg_left (H _ (he (rightP s) x)) (by positivity)) (le_of_eq (mul_one _))

lemma right_cost {k : ℕ} (f:Pics n) (v:Paint n) (hk:2^k ≤ n) (hl:k≤d.u) {D C}
   (h0:1≤C) (h: Tile (d.deckX k) C D f) (hp : Shelf D f) :
    d.von (d.passV k f v) ≤ (D+1:ℝ)^2*C^4*ratioN d.u k*(d.startd k).von v := by
   have ht (s i):
       (d.passV k f v s i)^4≤
             (D:ℝ)^4*(C^4)^4*∑ j∈d.midpoint k s,
                 if f (leftP s) i j≠0 then v (rightP s) j ^4 else 0 := by
       let S:=d.midpoint k s
       let g:Vec:= fun j=>f (leftP s) i j*v (rightP s) j
       have he (j) : (g j)^4 ≤ (C^4)^4*(if f (leftP s) i j≠0 then v (rightP s) j^4 else 0) := by
          by_cases hn:f (leftP s) i j≠0
          · unfold g; rw [ite_eq_left hn,mul_pow]
            obtain ⟨ha,hb⟩:=from_cap h.cap (leftP s) i j
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hb 4) (by positivity)
          simp only [g,hn,↓reduceIte]; rw [not_not.mp hn]; norm_num
       have hh:(S.filter fun j=>g j≠0).card≤D:= by
          refine le_trans (card_le_card ?_) (h.rows (leftP s) i S)
          intro j hj; obtain ⟨h1,h2⟩:=mem_filter.1 hj
          exact mem_filter.2 ⟨h1,fun h=>h2 (by unfold g; rw [h,zero_mul])⟩
       unfold passV; rw [mul_pow]
       change _ * (∑ j∈S,g j)^4≤ _
       apply le_trans (b:=(∑ j∈S,g j)^4)
       · have hz : (peeler n k)^4≤1:= calc
               _ ≤ (1:ℝ)^4 := pow_le_pow_left₀ (spins hk).1 (spins hk).2 _
               _ = _:=by ring
         exact le_trans (mul_le_mul_of_nonneg_right hz (by positivity)) (le_of_eq (one_mul _))
       rw [mul_assoc, mul_sum]
       exact (crowd S hh).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _=> he i) (by positivity))
   let e:=(D+1:ℝ)
   let z:=ratioN d.u k
   let V:=d.startd k
   have hC: 0≤ z:= (box0 _).le
   have hu:= V.vn0 v
   change _≤ e^2*C^4*z*V.von v
   apply (d.vm_le (by positivity)).2
   simp only [mul_pow, von_four]
   rw [d.vi_apply, V.vperm rightP,upper_flip hl]
   let t:=(C^4)^4
   have hiC : 0≤(e^2)^4*t:=by unfold t; positivity
   have hi: (∑ i∈range 0, i)=0:=by simp
   let g (s:Pool n) := ∑ i∈d.midpoint k s,v (rightP s) i^4
   let B:=(e^2)^4*t
   let X (s:Pool n) := ∑ i∈src d.S d.u s,d.passV k f v s i ^4
   change z^4 * scaleM d.N k * av X ≤ B*z^4 * (scaleM d.N k * av g)
   have he (s:Pool n) : X s≤ B*g s := by
      let S:=src d.S d.u s
      apply le_trans (sum_le_sum (fun i (_:i∈S)=> ht s i))
      rw [← mul_sum,sum_comm]
      have hh : ∀ j∈d.midpoint k s, ∑ i∈ S,
              (if f (leftP s) i j≠0 then v (rightP s) j ^4 else 0) ≤ D*v (rightP s) j^4 :=
           fun j _=> slots _ (by positivity) S _ (hp ..)
      have hx : 0≤ g s:= sum_nonneg fun i _=>by positivity
      apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum hh) (by positivity))
      rw [← mul_sum]
      have hl : (D:ℝ)≤e:=by unfold e; linarith
      have hz : 1≤e:=by unfold e; simp
      have hP : (D:ℝ)^4*D≤ (e^2)^4 := calc
         _ ≤ e^4*e:=by have he : 0≤(D:ℝ):=by positivity
                       gcongr
         _ = e^5:= by ring
         _ ≤ (e^2)^4 := by rw [← pow_mul]; exact pow_le_pow_right₀ hz (by omega)
      unfold B; change (D:ℝ)^4*t*((D:ℝ)*g s)≤_
      have ha := mul_le_mul_of_nonneg_right hP (show 0≤ t*g s by unfold t; positivity)
      linarith
   have hv:=av_mono he
   rw [av_cmul] at hv
   apply le_trans (mul_le_mul_of_nonneg_left hv (show 0≤ z^4 * scaleM d.N k from
                        mul_nonneg (by positivity) (scaleM_nn ..)))
   exact le_of_eq (by ring)

lemma pastime {k:ℕ} {p q :Pics n} {x y: Paint n} (hk:2^k≤n) (hl:k≤d.u) {C : ℝ} {D : ℕ}
    (h0:1≤C) (hp:Tile (d.deckX k) C D p) (hq:Tile (d.deckX k) C D q)
    (ht:Shelf D q) (hx:∀ s i,in01 (x s i)) :
    d.von (fun s i=>d.passV k p x s i-d.passV k q y s i) ≤
       2*D*(4*C^3) * (d.deckX k).terr p q +
                   (D+1:ℝ)^2*C^4*ratioN d.u k*(d.startd k).von (fun s i=> x s i-y s i) := by
   let f:Pics n:=fun s i j=>p s i j-q s i j
   let g:Paint n:=fun s i=>x s i-y s i
   have he : (fun s i=> d.passV k p x s i-d.passV k q y s i) =
               fun s i=>d.passV k f x s i+d.passV k q g s i:=by
      ext s i; unfold passV f g
      simp_rw [sub_mul,mul_sub,sum_sub_distrib,mul_sub] <;> ring
   rw [he]; apply (d.vplus (d.passV k f x) (d.passV k q g)).trans
   have hh : d.von (d.passV k f x) ≤ ((2*D:ℕ):ℝ)*(d.deckX k).ton f := by
      apply d.left_cost f x hk _ hx; intro s i S
      let A:=S.filter (fun j=>p s i j≠0)
      let B:= S.filter (fun j=>q s i j≠0)
      refine le_trans (card_le_card (t:= A∪B) ?_) ((card_union_le ..).trans ?_)
      · intro j hj; obtain ⟨h1,h2⟩:=mem_filter.1 hj
        by_cases hx:p s i j≠0
        · exact mem_union_left _ (mem_filter.2 ⟨h1,hx⟩)
        · apply mem_union_right _; apply mem_filter.2 ⟨h1,?_⟩; intro h; apply h2; unfold f; rw [h,not_not.mp hx]; ring
      · exact le_trans (add_le_add (hp.rows ..) (hq.rows ..)) (by linarith)
   refine add_le_add (hh.trans ?_) (d.right_cost q g hk hl h0 hq ht)
   have hi:= mul_le_mul_of_nonneg_left ((deckX d k).root_fee hp.cap hq.cap h0)
                            (show 0≤ (2*D:ℝ) by positivity)
   change 2*D*(d.deckX k).ton f≤ _ at hi
   push_cast <;> linarith

lemma pastbound {k D} {p:Pics n} {u:Paint n} {C} (hk:2^k≤n) (h:Tile (deckX d k) C D p)
    (hr:∀ s i,in01 (u s i)) (s i) : 0≤d.passV k p u s i∧d.passV k p u s i ≤ D*C^4 := by
   let S:=midpoint d k s
   let f:Vec:=fun j=>p (leftP s) i j
   let T:=∑ j∈S,f j *u (rightP s) j
   obtain ⟨h1,h2⟩:= spins hk
   have hz : 0≤T:=sum_nonneg fun i _=>mul_nonneg (h.cap ..).1 (hr ..).1
   have he : T≤ D*C^4 := by
      unfold T
      apply le_trans (b:=∑ j∈S, if f j≠0 then C^4 else 0)
      · apply sum_le_sum
        intro j hj
        by_cases hi : f j≠0
        · rw [ite_eq_left hi]
          obtain ⟨hx,hy⟩:=from_cap h.cap (leftP s) i j
          change 0≤f j at hx; change f j≤_ at hy
          nlinarith [(hr (rightP s) j).2]
        rw [ite_eq_right hi,not_not.mp hi,zero_mul]
      exact slots _ (by positivity) S _ (h.rows ..)
   change 0≤peeler n k*T∧ peeler n k*T≤_
   exact ⟨mul_nonneg h1 hz,le_trans (by nlinarith) he⟩

end Axis
end
end ExactDerandomization.Est

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_HierarchicalEstimator
attribute [-instance] _root_.OAI.ExactDerandomization.Grain.Print.instSubsingletonSaltOfNatNat
attribute [-simp] _root_.OAI.ExactDerandomization.Aurora.Folk.lowF _root_.OAI.ExactDerandomization.Helix.Foil.recovered _root_.OAI.ExactDerandomization.Helix.Foil.recovery _root_.OAI.ExactDerandomization.SiteX.Line.rolfe _root_.OAI.ExactDerandomization.SiteX.Line.rolff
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
lemma phase (h:v.SetUp) (i) : (v.stage i).i=i := by simp [stage,frame,Prize.index,h.init]
lemma rights (h:v.SetUp) (i) : (v.frame i).Correct:=Prize.all n h.correct i
lemma rankok (h:v.SetUp) (i) : Step (v.stage i).S (rate i) (v.stage i).C := by
    have he:= v.phase h i
    have hu := (v.rights h i).step
    change Step (v.stage i).S (v.stage i).f _ at hu; unfold Stg.f at hu; rwa [he] at hu
lemma fits (h:v.SetUp) {i} (hi:i≤v.roof) : 2^i ≤ n :=
    le_trans (Nat.pow_le_pow_right (by omega) hi) h.fuel

end Scene

lemma stayed (p : Const) (k l : ℕ) (he:l≤k+pad p) :
   rate k/rate l≤box (4*pad p) := by
   rcases le_total l k with hs|hs
   · rw [shrink hs]; calc _ ≤ (1:ℝ)^4 := pow_le_pow_left₀ (dry0 _).le (dry_one _) 4
                          _ ≤ _:=by norm_num; exact box_one _
   · rw [swell hs, ← boxM]; apply box_mono; omega

namespace Kind

lemma lowp (k : Kind) : delta ≤ k.theta := by cases k <;> norm_num [theta,delta,A]
lemma wall (p : Const) (k l) (v : Kind) {x} (h:x≤v.theta) :
    v.piece p k l x=0 := by
   cases v
   · exact bfrag_low _ _ _ _ h
   · exact bfrag_low _ _ _ _ h
   · exact Qc_low h
   · exact rzero _ h

end Kind

namespace Quest
variable (p:Quest)

lemma normal (s : Scene n) {p:Quest} (h:p.two=true) :
    p.need s=bed.pat (p.question s) (p.phi s) (p.damp s) := by
   have he(u i) : p.origin s u i=(p.question s).rawplus u.2.1 i := by
     simp only [origin,Ask.rawplus,Ask.raw,truth_second,h,ite_true, if_true]; rfl
   ext u i j
   simp only [need,bed.pat,Builder.wrapped,Ask.atomTrue,trio,h,show p.origin s u=
                   (p.question s).rawplus u.2.1 from funext (he u)]
   rfl

lemma dammed (s:Scene n) (x) : in01 (p.damp s x) := by
    unfold damp; split; apply gamma_mem; norm_num [in01]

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

lemma surround_exists {v C:ℝ} (h:0<v) : ∃ A, Surround v C A := by
   obtain ⟨c,hc,-⟩:= frag_switch (show v/2<3*v/4 by linarith)
   obtain ⟨p,hp⟩:=main_ts (C:=max C c) h
   obtain ⟨q,hq⟩:=supp_ts h
   refine ⟨max p q, fun i=>(hp _ (hc.raise (le_max_right ..)) (fun x hx=>?_ ) i).extend
                             (le_max_left ..),fun f hf he b=>?_,(hq false).extend (le_max_right ..)⟩
   · exact rising_bot (by linarith) hx
   · exact (hp _ (hf.raise (le_max_left ..)) (fun x hx=> he x (by linarith)) b).extend (le_max_left ..)

namespace Tonic
variable {p : Const} (u : Tonic p)
lemma size1 : 1 ≤ u.size := one_le_pow₀ u.one
lemma fee {q:Quest} {s:Scene n} (hv:Tonic s.P) {M} (h:q.ready s M) :
    TS q.tag.theta hv.R (q.trio s) :=
    hv.entry q.tag q.i q.a q.main q.two (q.ampl h)
end Tonic

lemma tonic_up (P : Const) : Nonempty (Tonic P) := by
   obtain ⟨c,hc⟩:=bin_reg P (Est.box (4*pad P))
   obtain ⟨p,hp⟩:=shoulder_reg P
   obtain ⟨s,hs,_⟩:=frag_switch (show delta<2*delta by norm_num [delta,A])
   let C:= max c (max p s)
   have he (v : Kind) (i k) (h:i≤ k+pad P) : Frag C (v.piece P k i) := by
       cases v
       · exact (hc k i none (stayed P k i h)).raise (le_max_left ..)
       · exact (hc k i (some _) (stayed P k i h)).raise (le_max_left ..)
       · exact hp.raise (by unfold C; grind)
       · exact hs.raise (by unfold C; grind)
   obtain ⟨x,hx⟩:= surround_exists (C:=C) (by norm_num : 0<(1/2:ℝ))
   obtain ⟨y,hy⟩:= surround_exists (C:=C) dp
   obtain ⟨z,hz⟩:= surround_exists (C:=C) (by norm_num [A] : (0:ℝ)<A)
   obtain ⟨g,hg,-⟩:=frag_switch (by norm_num : (1/4:ℝ)<1/2)
   obtain ⟨q,-,hq⟩:=frag_switch (by norm_num : (1/2:ℝ)<4/5)
   obtain ⟨r,-,hr⟩:=frag_switch (by norm_num : (1/4:ℝ)<1/2)
   let R:=max x (max y (max z (max g (max q r))))
   have hl : x≤R ∧ y≤R ∧ z≤R ∧ g≤R ∧ q≤R ∧ r≤R := by simp [R,le_max_iff]
   have hu {v A : ℝ} (h:Surround v C A) (e:A≤R):Surround v C R :=
         ⟨fun b=>(h.pre b).extend e,fun f ht hv b=>(h.main f ht hv b).extend e,h.more.extend e⟩
   have H (v:Kind) : Surround v.theta C R := by
      cases v
      · exact hu hx (by grind)
      · exact hu hx (by grind)
      · exact hu hz (by grind)
      · exact hu hy (by grind)
   refine ⟨⟨R,hg.one.trans hl.2.2.2.1,fun v i k a b h=>?_,fun v=>(H v).more,
                       hg.lip.raise (by grind),hq.lip.raise (by grind),hr.lip.raise (by grind)⟩⟩
   cases a
   · exact (H v).pre b
   exact (H v).main _ (he v i k h) (fun x hx=> v.wall P k i hx) b

namespace Quest
variable (q:Quest) (s:Scene n)
lemma kept {v:Trio} {C} (ht: TS q.tag.theta C v) (u: Builder.Block n) (p:Paint n)
    (h:∀ w x,in01 (p w x)) :
    Tile (q.plan s) (C^3) (width s.P) ((q.builder s).wrapped u v q.two p) :=
     Tile.extend ((q.builder s).tiling_out u ht (dp.trans_le q.tag.lowp) q.two p h)
         le_rfl (by dsimp only [builder,width]; omega)
lemma canon {M} (h:q.ready s M) (v:Tonic s.P) :
    Tile (q.plan s) v.size (width s.P) (q.need s) :=
     q.kept s (Tonic.fee v h) (q.origin s) (q.guardP s) fun _=>q.dammed s

lemma form0 {M} (h:q.ready s M) (e:s.SetUp) :
   SB (s.stage q.i).S (s.stage q.i).S (rate q.i) (s.P.T+1:ℝ) (q.question s).G := by
  let p:=s.stage q.i; let f:=rate q.i
  have hp := s.rankok e q.i
  have hh : p.f=f := by unfold Stg.f; rw [s.phase e]
  have hP : p.p=s.P:= s.aligned _
  change Step p.S f p.C at hp
  have hpf : Step p.S p.f p.C:=hh ▸ hp
  have hf := rate_pos q.i
  let T:ℝ:=s.P.T+1
  have hT1 : 1≤T:=by unfold T; simp
  have H (p : Mat) {v} (h : SB (s.stage q.i).S (s.stage q.i).S f v p)
           (he:v≤T): SB (s.stage q.i).S (s.stage q.i).S f T p :=
     ⟨h.nn,fun x y=>(h.key x y).trans (mul_le_mul_of_nonneg_right he hf.le),
      fun i=>(h.row i).trans he,h.loc⟩
  have hk {k} (he:k < s.P.T): SB p.S p.S f T (p.testG n k):=
     H _ (by rw [← hh]; exact p.tbounds n hpf k)
                   (by unfold T; have he1 : (k:ℝ)≤ s.P.T:=by exact_mod_cast he.le
                       linarith)
  unfold question
  obtain ⟨-,-,-,-,-,ht⟩:= h
  cases hu:q.tag
  · exact H _ hp hT1
  · next i=>
    have hp:=p.dbounds n hpf
    constructor
    · exact hp.nn
    · intro x y; change p.D n x y ≤ (s.P.T+1:ℝ)*f; simpa only [Nat.cast_add,Nat.cast_one,one_mul,hP,hh] using hp.key x y
    · intro x; exact (hp.row x).trans hT1
    · exact hp.loc
  · next b k=>
    rw [hu] at ht
    obtain ⟨hv,hh'⟩:=ht
    cases b
    · have he:= data_bounds hpf (p.cbounds n hpf k) (hh.symm ▸ hf)
      unfold Kind.matrix
      exact H _ (hh ▸ he) (by unfold T; have :=Nat.cast_le (α:=ℝ) |>.2 (le_of_lt hh'); linarith)
    · exact hk hh'
  · next k=>
    rw [hu] at ht; exact hk ht.2

set_option maxHeartbeats 800000 in
lemma free_mean {M} (h:q.ready s M) (e:s.SetUp) :
    let a := q.question s
    Ask.Valid a (axle q s) n := by
   have hx := q.form0 s h e
   let t:= s.stage q.i
   obtain ⟨hi,hu,hk,he,hq,hs⟩:=h
   have ht : t.i=q.i :=s.phase e _
   have he':t.p=s.P:=s.aligned _
   have hpf : Step t.S t.f t.C := by
        unfold Stg.f; rw [ht]; exact s.rankok e _
   refine ⟨e.ids _ hi,q.tag.lowp,s.fits e ?_,hk,s.fits e ?_, hx.nn,hx.row,?_⟩
   · change q.u≤_; omega
   · change q.a≤_; omega
   intro hn
   change q.tag.narrow=true at hn
   cases htag:q.tag <;> rw [htag] at hn <;> simp only [Kind.narrow,Bool.false_eq_true] at hn
   next b k=>
   rw [htag] at hs
   obtain ⟨h1,h2⟩:=hs
   unfold question
   simp only [htag]
   refine ⟨rfl,h1 ▸ hu, fun y hy hv=>?_⟩
   change t.gm n (steps q s) y ≠0 at hv
   have hg : 0 < t.gm n (steps q s) y:= lt_of_le_of_ne (gamma_mem ..).1 (Ne.symm hv)
   have hk : steps q s= if b then k+1 else s.P.T := by rw [steps,htag]
   rw [hk] at hg
   have hT: k<t.p.T :=by rw [he']; exact h2
   have hw : 2^t.i≤n:=by rw [ht]; apply s.fits e; omega
   cases b with
   | false=>
     simp only [Bool.false_eq_true,ite_false, if_false,← he'] at hg
     have hh:= t.cols n (e.ids _ hi) hpf hw hT hy hg
     change (rowhi t.S _ _ _).card*(rate q.a)≤limitJ s.P.J
     rw [← he',← show t.i=q.a from ht.trans h1]; exact hh
   | true=>
     simp only [ite_true, if_true] at hg
     have hh:= t.columns n (e.ids _ hi) hpf hw hT hy hg
     change (rowhi t.S _ _ _).card*(rate q.a)≤limitJ s.P.J
     rw [← he',← show t.i=q.a from ht.trans h1]; exact hh

end Quest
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

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset

namespace Tonic
variable {p : Const} (v : Tonic p)

lemma four : 4 ≤ v.bank := by
   unfold bank; have he:=v.size1; simp <;> positivity
lemma positiveT : 0<v.ticket := by have he:=v.four; exact mul_pos (by linarith) (box0 _)
lemma positiveC : 0≤v.clergy := by unfold clergy; have :=v.one; have :=v.positiveT; positivity

end Tonic

set_option maxHeartbeats 1000000 in
lemma finance {p : Const} (v:Tonic p) : Nonempty (Purse v) := by
   let c:=max v.size (max ((width p+1:ℝ)*v.size^2) (1+2*p.T/Hie.A))
   let s:=max v.ticket (max (Axis.fare v.size (width p)*(2*v.ticket)) (v.ticket+v.size*(width p+1:ℝ)*v.clergy))
   let b:ℝ:=2*width p*v.natural*v.ticket + (width p+1:ℝ)^2*v.size^4*v.ticket+
                      (width p*v.size^4)*4*v.clergy
   let t:=max (max b (Axis.paycheck c*s))
           (max (max (max 20 (8*(p.M:ℝ)*p.M)) (max (2*(p.M:ℝ)) (4*(p.T+1:ℝ))))
            (max (zeta*v.natural*v.ticket) (max (v.natural*v.ticket) (v.ticket+4*v.clergy))))
   refine ⟨⟨c,?_,?_,?_,s,?_,?_,?_,t,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩ <;> simp only [c,s,t,b,le_max_iff, le_refl, true_or, or_true]

namespace Purse
variable {p : Const} {v:Tonic p} (u:Purse v)

lemma toll_ok : 1 ≤ u.toll:=by linarith [u.toll1]

lemma credit : ∃ A0 : ℕ, u.askFor A0 := by

   obtain ⟨x,hx⟩ := exists_nat_ge (max u.prize (max u.venture (24*u.toll^2)))
   have he := box_big x; have hp:= v.four
   have ht (a:ℝ) (ha:a ≤ (x:ℝ)) : a*dry x≤v.bank := by
      refine le_trans ?_ (by linarith : (1:ℝ)≤v.bank)
      calc _ ≤ Est.box x * dry x := mul_le_mul_of_nonneg_right (by linarith) (dry0 x).le
           _ ≤ _:= le_of_eq (unify x)
   refine ⟨x,ht _ ?_,ht _ ?_,ht _ ?_⟩ <;> grind

end Purse

variable {n : ℕ} [Fact n.Prime]

namespace Tuned
variable {s : Scene n} {T:Tonic s.P} {M : ℕ} {r:Roll n}

lemma estimate (u:StepKey) {v : StepKey} (m k:ℕ) (hp:Connection u k s.P v)
    {q : ℝ} (h:q ≤ T.bank*allowance s.gap m v) :
       ratioN u.u v.u*q ≤ T.ticket*u.allowanceStep s.gap m k := by
   let B:=ratioN u.u v.u
   change B*q≤_
   have he := u.lower k hp.rank hp.epoch hp.turn s.gap m
   have ht : 0≤ T.bank:=by linarith [T.four]
   have hq:=mul_le_mul_of_nonneg_left h (show 0≤B from (box0 _).le)
   have hl:=mul_le_mul_of_nonneg_left he ht
   unfold Tonic.ticket B ratioN at *; linarith
lemma path (h:Tuned (s:=s) T M r) {m} (hi:m<M) {x : Quest} (he:x.ready s m)
    (u:StepKey) {k} (hk:Connection u k s.P (x.key s)) :
       ratioN u.u x.u*(x.plan s).terr (x.need s) ((r m).outR x) ≤
                           T.ticket*u.allowanceStep s.gap m k :=
  estimate u m k hk ((h.history m hi).r he).2.2.2
lemma route (h:Tuned (s:=s) T M r) {m} (hi:m<M) {x : Peek} (he:x.ready s m)
    (u:StepKey) {k} (hk:Connection u k s.P (x.key s)) :
       ratioN u.u x.u*(x.plan s).von (fun p i=>x.wear s p i-(r m).outV x p i) ≤
                           T.ticket*u.allowanceStep s.gap m k :=
  estimate u m k hk ((h.history m hi).v he).2

set_option synthInstance.maxSize 4096 in
lemma election (h:Tuned (s:=s) T M r) (m) (hi:m<M) (u : StepKey) (k j i)
    (g : ℝ→ℝ) (he : Lip T.R (fun t=>fourth (g t)))
    (hp:i ≤ s.P.T)
    (hr:∀ x< i,(detector j x).ready s m) (hk:∀ x< i,Connection u k s.P ((detector j x).key s)) :
    let p:= s.mode j j j
    ratioN u.u j * p.von (flawV (fun _ y=>g ((s.stage j).probed n i y)) (oracle r m j g i))
        ≤ T.clergy*u.allowanceStep s.gap m k := by
   intro d
   let C:= ratioN u.u j
   let V:=T.ticket*u.allowanceStep s.gap m k
   have hC : 0<C:=box0 _
   have h0 (x) (hi':x< i) :
      d.von (fun p i=> (detector j x).wear s p i - (r m).outV (detector j x) p i) ≤ V/C := by
     rw [le_div_iff₀ hC,mul_comm]
     exact h.route hi (hr x hi') u (hk x hi')
   let f (x:ℕ)(p:Pool n): Vec:=(s.stage j).testU n x
   let a (x:ℕ):=(r m).outV (detector j x)
   have he0 := d.leader_cost f a he (le_trans zero_le_one T.one) (fun i h=> h0 i h)
   have ha : (fun (_:Pool n) y=> g ((s.stage j).probed n i y))=Leader g i f:=by
      ext p y; exact (leaders_mean ..).symm
   change C*_≤_
   rw [ha]
   apply le_trans (mul_le_mul_of_nonneg_left he0 hC.le)
   have h1:0≤V:=by unfold V; exact mul_nonneg T.positiveT.le (StepKey.allow_p ..).le
   have hz : 0≤ T.R:=le_trans zero_le_one T.one
   have hh : (i:ℝ) ≤ (s.P.T:ℝ) := by exact_mod_cast hp
   calc _ = T.R*i*V := by field_simp
        _ ≤ (T.R*s.P.T*V:ℝ) := by gcongr
        _ = _ := by unfold Tonic.clergy V; ring

end Tuned
end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset

variable {n : ℕ} [Fact n.Prime]
namespace Quest
variable (q:Quest) (s:Scene n)

lemma ownedValid (e:s.SetUp) {M} (h:q.ready s M) (hv:q.two=true) :
     Ask.Valid (q.question s) (q.damp s) n := by
   obtain ⟨hx,hxa,hxb,hxc,hxd,hxe,hxf,hxg⟩:= q.free_mean s h e
   refine ⟨hx,hxa,hxb,hxc,hxd,hxe,hxf,?_⟩
   intro hs
   have he:q.main=true := by unfold two at hv; grind
   change q.tag.narrow=true at hs
   convert hxg hs using 1
   all_goals try with_reducible_and_instances rfl
   simp only [damp,he,hs,Bool.and_self,ite_true, if_true]

lemma amount (e:s.SetUp) {M} (h:q.ready s M) (hv:q.two=true) (x y)
   (hx:x∈(s.stage q.i).S) (hy:y∈(s.stage q.i).S) :
    (q.goal s).fm (q.need s) x y=q.phi s ((q.question s).d x y)*q.damp s y := by
   rw [normal s hv]
   have he : q.main=true := by unfold two at hv; grind
   exact bed.truth s.N (q.ownedValid s e h hv)
       (fun x hx=> by unfold phi; rw [ite_eq_left he]; exact q.tag.wall _ _ _ hx) _ _ hx hy

lemma slug (q:Quest) (s:Scene n) (h:q.two=true) :
   (q.goal s).BothPin (q.need s) := by rw [normal s h]; exact bed.twopin (n:=n) (q.question s) _ _ s.N _

lemma valid_E {M b k} (h:q.ready s M) (he:s.SetUp) (hm:q.main=true) (hx:q.tag=.echo b k)
    (x y) (hl:x∈(s.stage q.i).S) (hr:y∈(s.stage q.i).S) :
    rate q.i * (q.goal s).fm (q.need s) x y =
      if b=true then ((s.stage q.i).pilots n (k+1)).E x y else (s.stage q.i).corr n (k+1) x y := by
   have hv:q.two=true := by simp [two,hm,hx,Kind.paired]
   rw [q.amount s he h hv x y hl hr]
   let C:= (q.question s).G x y
   have ht : C≤ (s.P.T+1:ℝ)*rate q.i := (q.form0 s h he).key x y
   have hc : 0≤C:=(q.form0 s h he).nn x y
   let p:=s.stage q.i
   have ha : p.i=q.i := s.phase he _
   have ha1 : q.i=q.a:= by
       obtain ⟨-, -,-,-,-,hp⟩:=h; rw [hx] at hp; exact hp.1
   let f:=rate q.i
   have hp1 : p.f=f:=by unfold Stg.f; rw [ha]
   have hh := rate_pos q.i
   have heP : 0≤ C/f ∧ C/f≤ cap s.P := ⟨div_nonneg hc hh.le,le_trans
       ((div_le_iff₀ hh).2 ht) (by unfold cap; linarith)⟩
   have hq : q.phi s ((q.question s).d x y)=Q (C/f) := by
      have hu : (q.question s).d x y=C/f:=by simp only [Ask.d,question,← ha1]; rfl
      rw [hu,phi,ite_eq_left hm,hx,Kind.piece]
      simp only [Qc,clip,max_eq_right heP.1,min_eq_right heP.2]
   rw [hq]
   have hw (g : ℝ) : f*(Q (C/f)*g)= f*Q (C/f)*g := by ring
   change f*(Q (C/f)*_)=_
   rw [hw]; unfold damp steps; rw [hm,hx,Kind.narrow]
   have heh :=s.aligned q.i
   cases b
   · simp only [Bool.false_eq_true, ite_false, if_false,Bool.and_self,ite_true, if_true]
     have ht : C=p.nextG n k x y := by simp [C,question,hx,Kind.matrix,p]
     change _=correct p.f (p.nextG n k) (p.gm n p.p.T) x y
     rw [correct,hp1, ht,heh]
   · simp only [ite_true, if_true,Bool.and_self]
     have ht : C=p.testG n k x y := by simp [C,question,hx,Kind.matrix,p]
     change _=correct p.f (p.testG n k) (p.gm n (k+1)) x y
     rw [correct,hp1,ht]

end Quest

lemma peek_U (s:Scene n) (i j x) (h:x∈(s.stage i).S) :
   let p:= Peek.score i j
   let d:=p.plan s
   d.vm (d.spout (p.need s) s.P.J) x=

       U n d.S (p.question s).G i s.P.K s.P.J x := by
   intro p d
   apply d.expect_spout _ _ _ rfl ?_ h
   intro t x hx y hy
   let q:= p.question s
   change p.need s t x y=_
   unfold Quest.need Builder.wrapped Grid.result
   have hp : p.two=false:=by simp [p,Peek.score,Quest.two,Kind.paired]
   rw [hp]
   let u:=p.origin s t
   have hd : u=q.botRow:= funext fun i=>by simp [u,Quest.origin,Quest.truth_second,hp,q,Ask.botRow,Ask.raw]
   simp only [Grid.pre]
   rw [ite_eq_left (show x∈((p.builder s).sess t).src∧ y∈((p.builder s).sess t).dst∧
                                (True ∨ y∈((p.builder s).sess t).narrow) from ⟨hx,hy,Or.inl trivial⟩)]
   change (u x).val _ _ _ y * _ * _= _
   rw [hd]
   have he1 : ((p.builder s).sess t).sp=false := rfl
   have he2 : p.guardP s (crossP t) y=1 := by simp [p,Quest.guardP,Quest.damp,Peek.score,Kind.narrow]
   unfold Grid.incG
   rw [ite_eq_right (by simp only [he1]; decide),he2,mul_one,mul_one]
   unfold Blob.val
   change light _*gate delta _*1= _
   rw [mul_one]; unfold mark; congr 1
   exact q.hth ..

end
end ExactDerandomization.Net

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned

lemma ratioN_self (k : ℕ) : ratioN k k=1:=by simp [ratioN,Est.box]

end
end ExactDerandomization.Net

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned
variable {n : ℕ} [Fact n.Prime] {s:Scene n} {M:ℕ} {r:Roll n} {T:Tonic s.P}

lemma castVote (h:Tuned T M r) {m} (hz:m<M) (q : StepKey) (k l i)
    (hr:∀ x< s.P.T,(detector l x).ready s m)
    (hk:∀ x< s.P.T, Connection q k s.P ((detector l x).key s)) :
    ratioN q.u l*(s.mode l l l).von
        (flawV (candidate s l i) (carrier s r m l i)) ≤ T.clergy*q.allowanceStep s.gap m k := by
   by_cases hp:i=0
   · have he : (candidate s l i)=carrier s r m l i:= by
        ext; simp only [carrier,hp,ite_true, if_true,candidate,Stg.fac]
     rw [he]
     have ht : (s.mode l l l).von (flawV (carrier s r m l i) (carrier s r m l i))=0 := by
         simp only [flawV,sub_self,Axis.von]; exact Meter.Lzero ..
     rw [ht,mul_zero]; exact mul_nonneg T.positiveC (StepKey.allow_p ..).le
   have he:=h.election m hz q k l s.P.T boost T.boostR le_rfl hr hk
   have hc : (candidate s l i)= fun (_:Pool n) y=> boost ((s.stage l).probed n s.P.T y):= by
      ext; unfold candidate Stg.fac; rw [ite_eq_right hp,s.aligned]
   rw [hc,carrier,ite_eq_right hp]
   exact he

lemma candid (s : Scene n) (j i p x) : in01 (candidate s j i p x):= Stg.fac_mem ..
lemma bounder (s : Scene n) (r : Roll n) (m i j p x) : in01 (carrier s r m i j p x) := by
   unfold carrier; split
   · norm_num [in01]
   · exact rising_mem ..

namespace Scene
variable (s:Scene n)
lemma mature (i) : s.stage (i+1)=(s.stage i).next n := rfl
lemma reset (i u a) : s.mode (i+1) u a=(s.mode i u a).nextd s.P.M := by
   unfold mode; rw [mature]
   simp [Axis.nextd,Stg.next,s.aligned]

end Scene
end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned
set_option synthInstance.maxSize 4096
variable {n:ℕ} [Fact n.Prime] {s:Scene n} {q:Peek} {M:ℕ} {r: Roll n} {T:Tonic s.P}
namespace Peek

lemma gaze (h:s.SetUp) (q:Peek) (x) : in01 (q.pursue s x) := by
   unfold pursue; cases q.ask
   · exact (s.rights h q.i).win x
   · exact U_mem ..
lemma clear (h:s.SetUp) (q:Peek) (x y) : 0≤envtarget s q x y := by unfold envtarget ridge; split; exact (q.gaze h x).1; rfl

lemma shape (q : Peek) (s:Scene n) (M) : 0< (q.stair s M).key.r := by dsimp only [stair,key]; omega

lemma lensDue {c : ℝ} (h:s.SetUp) (hc:0 ≤ c) (u: Paint n) (p:Vec) (g:ℕ→Paint n)
    (hu:g 0=fun _ _=>0)
    (he:∀ x∈(q.plan s).S,(q.plan s).vm u x=p x)
    (hs:∀ m≤M-(q.stair s M).cut q.i,
           (q.plan s).von (fun s i=> u s i-g m s i) ≤ c*(q.stair s M).theta m q.i) :
    owed s q c M ⟨fun m=>core (g m),ridge p⟩ := by
   let d:=q.plan s
   let L:Line n:=⟨fun m=>core (g m),ridge p⟩
   change L.Due (q.stair s M) (q.stair s M).key.a (d.narrowed 0) _ false _
   apply Est.Line.plain hc (g:=core u)
   · intro i _ j _; exact clear h q i j
   · ext; dsimp only [L]; unfold core ridge; rw [hu]; split <;> rfl
   · intro x hx y hy
     change (d.narrowed 0).fm _ x y = ridge p x y
     rw [d.diagh]; unfold ridge; rw [show d.vm u x=p x from he x hx]
   intro m hm
   have hx :
      (fun s i j=>core u s i j-core (g m) s i j)=core (fun s i=>u s i-g m s i):= by
       ext; unfold core ridge; split; rfl; ring
   change (d.narrowed 0).ton (fun s i j=>core u s i j-core (g m) s i j) ≤ _
   rw [hx,d.diagonal]; exact hs m hm

lemma stance {q:Peek} (v:Purse T) (h:s.SetUp) (L:Flame n)
    (he:L.lamp=envtarget s q)
    (hp:L.tail=fun _ _=>0)
    (hs:∀ t∈L.rays,t.1=q.i∧owed s q v.toll M (L.lines t))
    (hm:(L.rays.card:ℝ)≤v.toll) :
   L.Owes (q.stair s M) ((q.plan s).narrowed 0) false v.toll := by
   refine ⟨q.shape s M,h.wind,v.toll_ok,fun t ht=> ?_,?_,?_,?_⟩
   · rw [(hs t ht).1,he]; exact (hs t ht).2
   · rw [hp]
     exact le_trans (le_of_eq (Meter.Lzero _))
            (mul_nonneg (le_trans zero_le_one v.toll_ok) (Stair.wide_nn ..))
   · apply le_trans (sum_le_sum (g:=fun _=>1) (fun i hi=>dry_one _))
     simpa using hm
   · intros; rw [he]; exact clear h ..

lemma dueProbe (v:Purse T) (h:s.SetUp) (hr:Tuned T M r)
    (hq:q.ready s M) {k} (he:q.ask=some k):
    (q.di s r k).Owes (q.stair s M) ((q.plan s).narrowed 0) false v.toll := by
   let a:= Peek.score q.i k
   let d:= q.plan s
   obtain ⟨hi,hl,hH,hL⟩:=hq
   rw [he] at hL; obtain ⟨hh,hv⟩:=hL
   have hz : d=a.plan s:=by unfold d plan a Peek.score Quest.plan; rw [hh]
   apply stance v h _ (by rfl) (by ext; simp [di,Flame.tail]) _ (by simpa [di] using v.toll_ok)
   intro t ht; simp only [di,mem_singleton] at ht; subst t
   refine ⟨rfl,?_⟩
   let u:=d.spout (a.need s) s.P.J
   let g:ℕ→Paint n:=fun m=> d.spout ((r m).outR a) s.P.J
   have hGo m (hp:m<M) : a.ready s m :=
     ⟨hi,by rfl,le_refl _,show q.i+m≤ s.roof by omega,show q.i+m≤ s.roof by omega, rfl, hv⟩
   have ha : a.ready s 0:= hGo 0 hr.hM
   have hk:= a.canon s ha T
   let c:= T.natural*T.ticket
   apply Est.Line.Due.enlarge ?_ v.rankT
   have hc:0≤T.natural:=by unfold Tonic.natural; have hh:=T.size1; positivity
   refine lensDue (c:=c) h (mul_nonneg hc T.positiveT.le) u (q.pursue s) g ?_ ?_ ?_
   · ext; unfold g; rw [hr.zero]; unfold Axis.spout
     apply le_antisymm (rank_le (le_refl _) (fun x _=>le_refl 0)) (rank_nn ..)
   · intro x hx
     unfold u; rw [hz]
     have heI:=peek_U s q.i k x hx
     unfold pursue; rw [he]; change _=(s.stage q.i).testU n k x
     rw [show q.plan s=a.plan s from hz]
     apply heI.trans
     unfold Stg.testU
     rw [s.phase h,s.aligned]
     rfl
   intro m hm
   have he1:m<M:=by
      have ht:= Stair.cut (q.stair s M) q.i
      have hg:0<(q.stair s M).cut q.i:=by unfold Stair.cut; omega
      have hh:=hr.hM; omega
   have hc:= hGo m he1
   have hR:= hr.path he1 hc (q.key s) (k:=q.i) (show Connection _ _ _ _ from by
     refine ⟨?_,show q.i≤q.i+pad s.P by omega,hl⟩
     unfold Peek.key a Peek.score Quest.key; rw [he]
     simp [Kind.depth]; omega)
   have hzv : (q.key s).u=a.u:=hh.symm
   rw [hzv, ratioN_self,one_mul] at hR
   let z:=(r m).outR a
   change d.von (fun s i=> u s i-g m s i)≤_
   unfold u g; rw [hz]
   have ht := (a.plan s).root_fee hk.cap ((hr.history m he1).r hc).1.cap T.size1
   have hu:=(a.plan s).rank_fee (a.need s) z s.P.J (show a.a≤a.u from le_rfl)
   rw [show ratioN (a.plan s).u (a.plan s).a=1 from ratioN_self _,one_mul] at hu
   apply le_trans hu
   apply ht.trans
   have hs:=mul_le_mul_of_nonneg_left hR (show 0≤ T.natural by unfold Tonic.natural; have ht:=T.size1; positivity)
   change T.natural*_ ≤ _
   apply hs.trans
   exact le_of_eq (by unfold c; rw [mul_assoc]; rfl)

end Peek
end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned
set_option synthInstance.maxSize 4096
variable {n:ℕ} [Fact n.Prime] {s:Scene n} {q:Peek} {M:ℕ} {r: Roll n} {T:Tonic s.P}

namespace Peek
lemma climb (q:Peek) (s:Scene n) {m M} (h:0<M) (he:m≤M-(q.stair s M).cut q.i): m<M:= by
   have hh : 0 < (q.stair s M).cut q.i := by unfold Stair.cut; omega
   omega

lemma dueStage {l m} (_:Purse T) (_:s.SetUp) (hr:Tuned T M r) (hp:q.ready s M)
   (he:q.i=l+1) (ha:m<M) (j : ℕ) :
    ratioN q.u l * (s.mode l l l).von
             (flawV (candidate s l j) (carrier s r m l j)) ≤
                T.clergy*(q.stair s M).theta m q.i := by
   obtain ⟨hx,hk,hb,_⟩:=hp
   refine castVote hr ha (q.key s) q.i l j ?_ ?_
   · intro i hi; exact ⟨show l≤ s.height by omega,le_rfl,
                               show l+m ≤ s.roof by omega,rfl,hi⟩
   intro i hi; refine ⟨?_,show l≤q.i+_ by omega,show l≤ q.u by omega⟩
   unfold key detector; rw [he]; dsimp [coreR]
   simp only [Nat.mul_add,Nat.mul_one,lag]; omega

/- generic minting case of direct W and passV -/
set_option maxHeartbeats 900000 in
lemma partners (v:Purse T) (h:s.SetUp) (hr:Tuned T M r) (hp:q.ready s M)
    {l i : ℕ} (he:q.i=l+1) (hi:i< s.P.M) (u:Paint n) (p : Vec) (g:ℕ→Paint n)
    (h0:g 0=fun _ _=>0)
    (hd:∀ x∈(s.stage l).S,(s.mode l q.u l).vm u x=p x)
    {c a : ℝ} (ha:0≤a)
    (hb:∀ m≤M-(q.stair s M).cut q.i,∀ s i,|g m s i|≤a)
    (hh:∀ m≤M-(q.stair s M).cut q.i,(s.mode l q.u l).von (fun s i=>u s i-g m s i) ≤
                       c*(q.stair s M).theta m q.i)
    (hz:c+a*4*T.clergy≤ v.toll) :
   let F:=fun m=> vim s.P.M i (fame (carrier s r m l i) (g m))
   let H:= mint s.P.M i (fun x=> (s.stage l).fac n x i*p x)
   owed s q v.toll M ⟨fun m=> core (F m),ridge H⟩ := by
   let X:=s.P.M
   have hX:0<X:= Nat.pos_of_ne_zero (by unfold X; omega)
   let d:=s.mode l q.u l
   let b:=candidate s l i
   let f:=vim X i (fame b u)
   have hc : (q.plan s).S=copyZone X (s.stage l).S:=by
      unfold plan; rw [he,s.reset]; rfl
   intro F H
   refine lensDue h (le_trans zero_le_one v.toll_ok) f H F ?_ ?_ ?_
   · ext; unfold F vim mint fame; split <;> simp_all
   · intro x hx
     have hs : (q.plan s).vm f = (d.nextd X).vm f:= rfl
     rw [hs]
     unfold f; rw [d.vim_mean hX h.radix_small]
     unfold H mint; split
     · rw [hc] at hx
       have hu: x/X∈(s.stage l).S:=(member_copy hX).1 hx
       have hp:= hd _ hu
       change d.vm u (x/X)=_ at hp; change _=_*p (x/X); rw [← hp]
       unfold Axis.vm Env.cond fame b candidate
       rw [av_cmul]
     · rfl
   intro m hm
   have ho: q.u ≥ l := by have :=hp.2.1; omega
   let x:= carrier s r m l i
   let p:Paint n:= fun t i=>fame b u t i-fame x (g m) t i
   have hN (f:Paint n) : (q.plan s).von f=(d.nextd X).von f := by
       have h : q.plan s=(s.mode l q.u q.i).nextd X:=by
           unfold plan; nth_rw 1 [he]; exact s.reset ..
       rw [h]; rfl
   rw [hN]; unfold f F
   rw [d.vim_cost hi h.radix_small]
   change d.von p ≤_
   have hg := d.fame_fee ha (candid s l i) (bounder s r m l i)
                                (hb m hm) (show l≤d.u from ho) (p:=u)
   apply hg.trans
   let z:=(q.stair s M).theta m q.i
   have ht:=dueStage v h hr hp he (q.climb s hr.hM hm) i
   change ratioN d.u l*(d.startd l).von (flawV b x)≤ _ at ht
   have he1:=hh m hm
   change d.von _ ≤ c*z at he1
   have h1: 0≤z:= Stair.theta_nn ..
   change ratioN d.u l*_≤T.clergy*z at ht
   change _+_*(d.startd l).von (flawV b x)≤ v.toll*z
   linarith [mul_le_mul_of_nonneg_left ht (show 0≤a*4 by linarith),mul_le_mul_of_nonneg_right hz h1]

lemma prior {l m u} (hp:q.ready s M) (he:q.i=l+1) (hh:m<M) (hl:l≤u) (hs:u≤q.u) :
   (prizep l u).ready s m ∧ Connection (q.key s) q.i s.P ((prizep l u).key s) := by
   obtain ⟨ha,hb,hc,hv⟩:=hp
   refine ⟨⟨show l≤ s.height by omega,hl,show u+m≤ s.roof by omega,trivial⟩,
            ?_, show l≤q.i+_ by omega,hs⟩
   unfold key prizep; rw [he]; simp only [coreR,lag,Nat.mul_add,Nat.mul_one]; omega

lemma ownsPrime (v:Purse T) (h:s.SetUp) (hr:Tuned T M r) (hp:q.ready s M)
   {l i} (he:q.i=l+1) (hi:i< s.P.M) :
   owed s q v.toll M (q.primeQ s r l i) := by
   let p:= prizep l q.u
   let w:= (s.frame l).W
   let a m:= (r m).outV p
   have hl:l≤q.u:= by have :=hp.2.1; omega
   refine partners v h hr hp he hi (fun _=>w) w a ?_ (by intro x hx; rw [Axis.vdet])
                     (by norm_num : (0:ℝ)≤1) ?_ (c:=T.ticket) ?_ (by simpa using v.oneT)
   · unfold a; rw [hr.zero]; rfl
   · intro m hm s' j
     have hh:=q.climb s hr.hM hm
     have hf:= (hr.history _ hh).v (prior hp he hh hl le_rfl).1 |>.1 s' j
     exact (abs_of_nonneg hf.1).le.trans hf.2
   intro m hm
   have hh:= q.climb s hr.hM hm
   obtain ⟨hs,he⟩:= prior hp he hh hl le_rfl
   have hp:= hr.route hh hs _ he
   rw [show (q.key s).u=p.u from rfl,ratioN_self,one_mul] at hp
   exact hp

end Peek
end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned
set_option synthInstance.maxSize 4096

variable {n:ℕ} [Fact n.Prime] {s:Scene n} {q:Peek} {M:ℕ} {r: Roll n} {T:Tonic s.P}
namespace Peek

set_option maxHeartbeats 1100000 in
lemma ownsMix (v:Purse T) (h:s.SetUp) (hr:Tuned T M r) (hp:q.ready s M)
   {l i} (he:q.i=l+1) (hi:i< s.P.M) :
   owed s q v.toll M (q.syncQ s r l i) := by
   let p:=s.frame l
   let A:= s.P.T; let d:=s.mode l q.u l
   let F:=p.P.corr n A; let w:= p.W
   let b:=bay s l q.u
   let p1:Paint n := fun _=>w
   let u:=d.passV l (b.need s) p1
   let U:=mv p.P.S F w
   let vV:=prizep l l
   let g m:=d.passV l ((r m).outR b) ((r m).outV vV)
   let C:= T.size; let D:=width s.P
   let a:ℝ:= D*C^4
   let c:= 2*D*T.natural*T.ticket+(D+1:ℝ)^2*T.size^4*T.ticket
   have hh: l ≤ q.u:= by have :=hp.2.1; omega
   have hA:0< s.P.T:=s.P.tOK.1
   have hb (m) (hm:m<M) : b.ready s m := by
      obtain ⟨ha,hb,hc,_⟩:=hp
      exact ⟨show l≤ s.height by omega,hh,le_refl l,show q.u+m≤ s.roof by omega,
               show l+m≤ s.roof by omega,rfl,show A-1< s.P.T by unfold A; omega⟩
   have hC := hb 0 hr.hM
   have hl:= s.fits h (show l≤ s.roof from by obtain ⟨ha,hb,hc,_⟩:=hp; omega)
   have hc := b.canon s hC T
   refine partners v h hr hp he hi u U g ?_ ?_ (show 0≤a by unfold a; positivity) ?_ (c:=c) ?_ v.hugeT
   · unfold g; rw [hr.zero]; ext; simp [Axis.passV, Tick.empty]
   · intro x hx
     change d.vm u x=U x
     rw [show u=d.passV l (b.need s) (fun _=>w) from rfl,
          d.passV_id l (b.need s) w (Quest.slug b s rfl) hx]
     unfold U mv; rw [mul_sum]
     apply sum_congr rfl; intro j hj
     have HH:= b.valid_E s (k:=A-1) hC h rfl rfl x j hx hj
     have ha : A-1+1=A:=by unfold A; omega
     change rate l * (b.goal s).fm _ x j= if false=true then _ else p.P.corr n (A-1+1) x j at HH
     rw [ite_eq_right (by decide),ha] at HH
     rw [← mul_assoc]; exact congrArg (fun v=> v*w j) HH
   · intro m hm x j
     have hx:= q.climb s hr.hM hm
     have he1:= (hr.history _ hx).r (hb m hx)
     have hZ:= (hr.history _ hx).v (prior hp he hx le_rfl hh).1
     have hs:0≤g m x j∧g m x j≤a:= d.pastbound hl he1.1 hZ.1 x j
     exact (abs_of_nonneg hs.1).le.trans hs.2
   intro m hm
   have hx:=q.climb s hr.hM hm; let y:=(q.stair s M).theta m q.i
   have h1:= (hr.history _ hx).r (hb m hx)
   have h3 (i) : in01 (w i):=(s.rights h l).win i
   let z:=(r m).outV vV
   let f:=(r m).outR b
   have hp1:= d.pastime (k:= l) (x:=p1) (y:=z) hl hh T.size1 hc h1.1 (h1.2.1 rfl) (fun _=>h3)
   have hz : Connection (q.key s) q.i s.P (b.key s):= by
      refine ⟨?_, show l≤q.i+pad s.P by omega,le_refl _⟩
      unfold key b Quest.key bay; rw [he]; dsimp [Kind.depth]
      simp only [coreR,lag,Nat.mul_add,Nat.mul_one]
      omega
   have hP := hr.path hx (hb m hx) _ hz
   rw [show (q.key s).u=b.u from rfl, ratioN_self,one_mul] at hP
   obtain ⟨hR,hR1⟩:= prior hp he hx le_rfl hh
   have hV:=hr.route hx hR _ hR1
   change ratioN d.u l*(d.startd l).von (fun s i=> p1 s i-z s i)≤ T.ticket*y at hV
   change (d.deckX l).terr (b.need s) f≤ T.ticket*y at hP
   apply hp1.trans
   let C := T.natural
   have hu:0≤ 2*(D:ℝ)*C := by unfold C Tonic.natural; have :=T.size1; positivity
   have hs:0≤(D+1:ℝ)^2*T.size^4:=by positivity
   have ht:=mul_le_mul_of_nonneg_left hP hu
   have hv:=mul_le_mul_of_nonneg_left hV hs
   change 2*D*C*_+(D+1:ℝ)^2*T.size^4* _ * (d.startd l).von (fun s i=>p1 s i-z s i) ≤ c*y
   change 2*D*C*(d.deckX l).terr (b.need s) f+ (D+1:ℝ)^2*T.size^4*ratioN d.u l* _ ≤ _
   unfold c; unfold C at *; linarith

lemma home {l} (he:q.i=l+1) (hw:q.ask=none) :
   (q.roy s r l).tail=fun _ _=>0 := by
  let p:=s.frame l; let K:=s.P.M; let A:=s.P.T
  have hK := s.aligned l
  change p.P.p=s.P at hK
  have hM:0<K:=by unfold K; have :=s.P.mOK; omega
  ext x y
  unfold Flame.tail; dsimp only [roy]; rw [sub_zero,sum_product,sum_singleton]
  let v:=mv p.P.S (p.P.corr n A) p.W
  have hs : q.pursue s x =
       p.P.fac n (x/K) (x%K)*(p.W (x/K)+v (x/K)) := by
     unfold pursue; rw [hw,he]; change (p.P.project n _) x=_
     change p.P.project n (p.W+mv p.P.S (p.P.corr n p.P.p.T) p.W) _=_
     simp only [Stg.project,hK]; rfl
  let f (i:ℕ) := (if i<K then q.primeQ s r l i else q.syncQ s r l (i-K)).account x y
  change ridge (q.pursue s) x y - ∑ i∈range (2*K), f i=0
  rw [show 2*K=K+K by omega,sum_range_add]
  let j : ℕ := x%K
  let f' (i:ℕ):= f i+f (K+i)
  have hv (i) (hi:i<K) :
      f' i= if x=y ∧ x%K=i then
       p.P.fac n (x/K) i*(p.W (x/K)+v (x/K)) else 0 := by
    have h1 : ¬K+i<K:=by omega
    have h2 : K+i-K=i:=by omega
    unfold f' f; rw [ite_eq_left hi, ite_eq_right h1,h2]
    dsimp only [primeQ,syncQ,ridge,mint]
    by_cases he:x=y
    · subst y; by_cases hk:x%s.P.M=i <;>
        simp [hk,p,v,A,K,mul_add]
    · simp [he]
  rw [← sum_add_distrib]
  change _ - ∑ i∈range K,f' i=0
  have hj:j<K:=Nat.mod_lt _ hM
  rw [sum_eq_single j,hv j hj]
  · unfold ridge; split
    · next h=> rw [ite_eq_left ⟨h,rfl⟩,hs]; ring
    · next h=> rw [ite_eq_right (fun e=> h e.1)]; ring
  · intro i hi hk; rw [hv i (mem_range.mp hi), ite_eq_right (fun e=>hk (Eq.symm e.2))]
  · simp [hj]

end Peek
end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned

set_option synthInstance.maxSize 4096
variable {n:ℕ} [Fact n.Prime] {s:Scene n} {q:Peek} {M:ℕ} {r: Roll n} {T:Tonic s.P}
namespace Peek

lemma owedPeek (v:Purse T) (h:s.SetUp) (hr:Tuned T M r) (hp:q.ready s M) :
   (q.weave s r).Owes (q.stair s M) ((q.plan s).narrowed 0) false v.toll := by
   unfold weave
   cases he:q.ask
   · cases hc:q.i
     · refine stance v h _ rfl ?_ ?_ ?_
       · ext; simp [Flame.tail]
       · simp
       · simp <;> linarith [v.toll_ok]
     · next l=>
       apply stance v h _ rfl (home hc he)
       · intro t ht
         unfold roy at ht
         obtain ⟨ha,hb⟩:= mem_product.mp ht
         refine ⟨mem_singleton.1 ha,?_⟩
         unfold roy; dsimp only
         split
         · next hz=>exact ownsPrime v h hr hp hc hz
         next hz=>
         replace hb:=mem_range.1 hb
         exact ownsMix v h hr hp hc (by omega)
       · simp only [roy,card_product,card_singleton,one_mul,card_range,Nat.cast_mul,Nat.cast_ofNat]
         exact v.tollM
   · next k=>exact dueProbe v h hr hp he

lemma objective : (q.weave s r).lamp=ridge (q.pursue s) := by
    unfold weave; cases q.ask <;> try rfl
    cases q.i<;>rfl

lemma contentsPeek (v:Purse T) (h:s.SetUp) (hM:0<M→Tuned T M r)
   (hp:q.ready s M) (hw:v.askFor s.gap):
    let u:=(current s r M).outV q
    (∀ p i,in01 (u p i)) ∧ (q.plan s).von (fun p i=>q.wear s p i-u p i)≤ T.bank*allowance s.gap M (q.key s) := by
    let d:=q.plan s
    dsimp only [current]; split
    · next hi=>
      let a:=q.activeV s r M; let p:= q.wear s
      have h0:0<M:= by by_contra! he; simp [onQ,Nat.eq_zero_of_le_zero he] at hi
      have ht:= Axis.drawn d (owedPeek v h (hM h0) hp) (f:=q.pursue s)
                          (fun x _=> q.gaze h x) (fun x hx=> by rw [objective]; simp [ridge])
      refine ⟨Axis.boundsC _ _ _,?_⟩
      let f:Paint n:=fun s i=> p s i-a s i
      have he : d.von f=d.von (fun s i=> a s i-p s i) := by
         have he: (fun s i=> a s i-p s i)=fun s i=> -f s i:=by unfold f; ext; ring
         rw [he]; exact (Meter.Lneg ..).symm
      change d.von f≤_
      rw [he]
      apply ht.trans
      let A:=allowance s.gap M (q.key s)
      change 6*((4*v.toll^2)*(A*dry s.gap)) ≤ _
      have hc:0≤A:=(StepKey.allow_p ..).le
      have he:= mul_le_mul_of_nonneg_right hw.2.2 hc
      change _ ≤ T.bank*A
      linarith
    next hi=>
    refine ⟨fun i _=>by norm_num [in01],?_⟩
    have he := h.count q.i hp.1
    have h0 := d.tvh (p:= q.wear s) (s.fits h (show q.u≤ s.roof by obtain ⟨_,_,_,_⟩:=hp; omega)) he (fun i x=> q.gaze h x)
    simp only [sub_zero]
    apply h0.trans
    have hv : 1≤allowance s.gap M (q.key s) := StepKey.inactive (q.key s)
                 (by unfold onQ at hi; unfold Est.active; simpa using hi)
    nlinarith [T.four]

end Peek

lemma origin0 (s:Scene n) : forecast s 0 = Tick.empty n := by
   unfold forecast current
   simp only [Tick.empty, onQ,Nat.zero_div,Nat.not_lt_zero,decide_false, Bool.false_eq_true,ite_false, if_false]

/-- Error and finite-index bounds of the actual (no fingerprint)
estimates by statistical budget recursion. -/
lemma error_estimate (v:Purse T) (h:s.SetUp) (hw:v.askFor s.gap) (M) :
    Trust T M (forecast s M) := by
    induction M using Nat.strong_induction_on with
    | h M ih=>
      have hp (hr:0<M) : Tuned T M (rolls s M) := by
          refine ⟨hr,?_,by rw [vault _ _ hr,origin0]⟩
          intro m hm; rw [vault _ _ hm]; exact ih m hm
      exact ⟨fun {q} hr=> Quest.contents v h hr hp hw,fun {q} hr=> Peek.contentsPeek v h hp hr hw⟩

end
end ExactDerandomization.Net

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ProbabilityDecision
attribute [-instance] _root_.OAI.ExactDerandomization.Grain.Print.instSubsingletonSaltOfNatNat _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Helix.Foil.recovered _root_.OAI.ExactDerandomization.SiteX.Line.rolfe _root_.OAI.ExactDerandomization.SiteX.Line.rolff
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

namespace Wares

lemma choose : ∃ w:Wares,Nonempty w.Proof := by
   obtain ⟨p⟩:= Hie.exists_const
   obtain ⟨t⟩:= tonic_up p
   obtain ⟨v⟩:= finance t
   obtain ⟨a,h⟩:= v.credit
   obtain ⟨l,hl⟩:= find_lam 18
   exact ⟨⟨p,a,l⟩,⟨⟨t,v,h,hl⟩⟩⟩

end Wares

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

lemma answer (e : P.Space) :
    (H P x u).v (P.first x) = (P.mach.acceptanceProbability x (P.clock x):ℝ) :=
    congrArg (fun t:ℚ=>(t:ℝ)) (P.fair e x)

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

lemma identity {p:m.w0.Proof} (he:m.ready p) :
    |m.s.H.v m.x0-m.view.pursue m.s m.i| ≤ 1/32 := by
   let C:=m.s.H
   let c:=m.B
   have hh : C.P.i=0:= rfl
   have hs := m.lineup he
   have hk:C.Correct:=hs.correct
   have hp : 2^(C.P.i+c) ≤ n := by
       rw [hh,zero_add]
       apply m.s.fits hs
       change c≤ m.w0.ceiling m.B; unfold c Wares.ceiling; omega
   have hx:= C.finish n hk c hp m.x0
   change |C.v _-(C.iterate n c).W (C.child m.x0 c)| ≤ _
   rw [abs_of_nonneg hx.1]; apply hx.2.trans; rw [hh,zero_add]
   have hZ : C.P.S.card ≤ 2^m.B := by
       change (range _).card≤_
       rw [card_range]; exact he.2.1
   apply le_trans (b:=(Est.box c)^2*rate c)
   · apply mul_le_mul_of_nonneg_right _ (rate_pos _).le
     push_cast
     have hR : (C.P.S.card:ℝ)≤2^c:=by exact_mod_cast hZ
     unfold Est.box
     nlinarith [show 0≤(2:ℝ)^c by positivity]
   rw [rr,show (Est.box c)^2*dry c^4=dry c^2 from ?_]
   · have he1 : 0≤dry c:= (dry0 _).le
     have ht:= dry_mono (show 6 ≤ c from he.1)
     norm_num [dry,Est.box] at ht
     unfold dry Est.box at *
     nlinarith
   have he:= unify c
   linear_combination (norm := ring_nf) ((Est.box c*dry c)+1) * dry c^2 * he

lemma rank_allow :
    allowance m.s.gap m.top (m.view.key m.s) =
       dry (m.w0.density m.B) * dry m.B ^2 := by
   let w:=m.w0; let B:=m.B
   change dry (8*(w.tolls B+w.density B+2*B)/8) *
           Est.box (2*B+2*B+w.A0*(1+coreR w.p B+ 0))= _
   have ht : 2*B+2*B+w.A0*(1+coreR w.p B+0)=w.tolls B:=by unfold Wares.tolls; ring
   rw [ht,Nat.mul_div_cancel_left _ (by omega),dryP,dryP,Nat.mul_comm 2,dryM]
   change (dry (w.tolls B)*_ * _)*Est.box (w.tolls B)=dry _*_
   rw [show ∀ x y z v:ℝ,(x*y*z)*v=x*v*y*z by intros; ring,reunite,one_mul]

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
lemma designate {f:Paint n} (h:m.P.Space) (hr:m.ready p) :
    |m.d.vm f m.i| ≤ (m.s.N:ℝ)*m.d.von f := by
   let d:=m.d
   let P:=pct n d.u
   let a : ℝ:=d.N
   let x:=m.i
   let k:= d.vm f x
   have hu : d.u=m.B :=rfl
   have heB : 2^d.u≤n:= by
       rw [hu]
       have he:= m.lineup hr
       apply m.s.fits he

       change m.B ≤ m.w0.ceiling _; unfold Wares.ceiling; omega
   have hx := m.origin h
   have hF: k^4 ≤ d.vm (fun s i=> f s i^4) x := by apply av_four_le
   have hA:a≥1:=by
       change (1:ℝ) ≤ (2^(m.w0.density m.B):ℕ)
       exact_mod_cast (show 0< (2^(m.w0.density m.B):ℕ) by positivity)
   have ht i : 0≤ d.vm (fun s i=>f s i^4) i := av_nonneg _ (by intros; positivity)
   have hR : 0< rate d.u:=rate_pos _
   have hp : rate d.u ≤ P:=(pct_bounds heB).1
   let u:=scaleM d.N d.u
   have hs :
      u*P*k^4 ≤d.von f^4 := calc
      _ ≤ u*(P*(d.vm (fun s i=>f s i^4) x)):=by
            have hv := mul_le_mul_of_nonneg_left hF
               (mul_nonneg (scaleM_nn d.N d.u) (hR.le.trans hp))
            dsimp only [u] <;> linarith
      _ ≤ _:= by
         rw [d.von_four,d.vpivot]
         apply mul_le_mul_of_nonneg_left _ (scaleM_nn ..)
         exact single_le_sum (f:=fun i=>P*(d.vm (fun s i=>f s i^4) i))
                    (fun i _=>mul_nonneg (hR.le.trans hp) (ht i)) hx
   have ha : 0<a*rate d.u:=mul_pos (by linarith) hR
   have he : a*(u*P*k^4) ≥ k^4 := by
      have hN:0<(d.N:ℝ) := by change 0<a; linarith
      unfold u scaleM a
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hp (show 0≤k^4 by positivity)]
   change |k| ≤ a*d.von f
   have hu0 :=d.vn0 f
   conv_lhs=>rw [← four_fourth (abs_nonneg _)]
   conv_rhs=> rw [← four_fourth (show 0≤a*d.von f by positivity)]
   rw [Meter.abs4,mul_pow]
   apply fourth_mono
   have he0:a≤a^4:=by simpa using pow_le_pow_right₀ hA (show 1≤(4:ℕ) by omega)
   exact le_trans he ((mul_le_mul_of_nonneg_left hs (by linarith :0≤a)).trans
         (mul_le_mul_of_nonneg_right he0 (by positivity)))

set_option maxHeartbeats 500000 in
lemma designate_est (h:m.P.Space) (hr:m.ready p) :
    |m.view.pursue m.s m.i-m.d.vm m.oracleV m.i| ≤ 1/32 := by
   have he:=m.lineup hr
   have hs : Trust (s:=m.s) p.T m.top (Net.forecast m.s m.top) := error_estimate (s:=m.s) p.v he p.credit _
   have hv := hs.v m.reachesB
   let u:=m.view.wear m.s
   let F:= fun (s:Pool n) (i:ℕ)=> u s i-m.oracleV s i
   have hx := m.designate (f:=F) h hr
   unfold F at hx; rw [Axis.vmean_sub] at hx
   have hh:m.d.vm u=m.view.pursue m.s:=Axis.vdet ..
   rw [hh] at hx
   apply hx.trans
   have hT :=mul_le_mul_of_nonneg_left hv.2 (show (0:ℝ)≤ m.s.N by positivity)
   apply hT.trans
   rw [m.rank_allow]
   let d:=m.w0.density m.B
   have hd : (m.s.N:ℝ)=Est.box d := by change ((2^d:ℕ):ℝ)=_; simp [Est.box]
   rw [hd]
   have hu : Est.box d * (p.T.bank * (dry d * dry m.B^2))=p.T.bank*dry m.B^2 := by
      have hh:= unify d
      linear_combination (norm := ring_nf) p.T.bank*dry m.B^2*hh
   change Est.box d * (p.T.bank*(dry d*dry m.B^2)) ≤ _
   rw [hu]
   calc p.T.bank * dry m.B^2 ≤ Est.box m.B*dry m.B^2 := by gcongr; exact hr.2.2.1
        _ = dry m.B := by rw [pow_two,← mul_assoc,unify,one_mul]
        _ ≤ _:= (dry_mono hr.1).trans (by norm_num [dry,Est.box])

lemma place (f:Pool n→ℝ) :
    av (fun s:Pool n=> if m.polls s then f s else 0)=
        pct n m.B *m.d.vm (fun s _=>f s) m.i := by
   let P (u : Pool n) := hit m.B (↑m.i:ZMod n) u.1
   have ht:= @Env.two_cond n 0 _ m.B 0 (m.i:ZMod n) 0 f
   simp only [Env.mask,allhit,and_true,pct_c0,mul_one] at ht
   exact ht

lemma yard (f:Pool n→ℝ)
    (h : ∀ s,m.polls s → |f s-m.oracleV s m.i| ≤ 1/32) :
    |m.jury f-m.d.vm m.oracleV m.i| ≤ 1/32 := by
   unfold jury Axis.vm Env.cond
   let o:Env.Slice n m.B 0 0→Pool n :=
                  Env.outward m.B 0 (m.i:ZMod n) 0
   have hh (u : Env.Slice n m.B 0 0) := h (o u) (Env.hits ..).1
   let v u:=f (o u)-m.oracleV (o u) m.i
   have he : -(1/32:ℝ) ≤ av v ∧ av v≤1/32 := by
      refine ⟨?_,?_⟩
      · refine le_trans ?_ (av_mono (g:=v) (f:=fun _=> -(1/32:ℝ)) (fun i=>(abs_le.1 (hh i)).1))
        rw [av_const]
      refine le_trans (av_mono (f:=v) (g:=fun _=> (1/32:ℝ)) (fun i=>(abs_le.1 (hh i)).2)) ?_
      rw [av_const]
   unfold v at he; rw [av_sub] at he; rw [abs_le]; exact he

lemma probes (h:m.P.Space) (hr:m.ready p) (f:Pool n→ℝ)
    (he: ∀ s,m.polls s → |f s - m.oracleV s m.i|≤1/32) :
    |(m.P.mach.acceptanceProbability m.x (m.P.clock m.x):ℝ)-m.evidence f| < 1/8 := by
   rw [← Raw.answer _ _ m.w0 h]
   have h1:= m.identity hr; have h2:= m.designate_est h hr
   have h3 := m.yard f he
   change |m.s.H.v m.x0-m.jury f| < 1/8
   rw [abs_le] at *; rw [abs_lt]
   constructor <;> linarith [h3.1,h3.2,h1.1,h1.2,h2.1,h2.2]

/-- Compare arithmetic rather than doing probability tests. -/
lemma tally_eq (f:Pool n→ℝ) :
    (∑ s∈ univ.filter (fun s:Pool n=>m.polls s),f s) =
        ((univ.filter (fun s:Pool n=>m.polls s)).card:ℝ) * m.evidence f := by
   let S:=univ.filter fun s:Pool n=>m.polls s
   have he (f: Pool n→ ℝ) : ∑ s∈S,f s=
          (Fintype.card (Pool n):ℝ)*(pct n m.B * m.jury f) := by
      rw [show m.jury f=m.d.vm (fun s _ => f s) _ from rfl,← m.place f,av_card]; exact sum_filter ..
   have hi := he (fun _=>1)
   simp only [sum_const,nsmul_eq_mul,mul_one] at hi
   have hx : m.jury (fun _=>1)=1:= congrFun (m.d.vdet (n:=n) (fun _=>1)) m.i
   rw [hx,mul_one] at hi
   change _=(S.card:ℝ)*_
   rw [he,hi,mul_assoc]; rfl
lemma quorum :
    0<(univ.filter fun s:Pool n=>m.polls s).card := by
   apply card_pos.mpr
   let P:=Env.Slice n m.B 0 0
   have hp:Nonempty P:=by unfold P; infer_instance
   obtain ⟨x⟩:=hp
   exact ⟨Env.outward _ _ (↑m.i:ZMod n) 0 x,mem_filter.mpr ⟨mem_univ _,
                          (Env.hits ..).1⟩⟩
end Matter

end
end ExactDerandomization.Stage

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_FiniteFieldPrograms
attribute [-instance] _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.Reed.Board.numbers _root_.OAI.ExactDerandomization.SiteX.Line.rolfe _root_.OAI.ExactDerandomization.SiteX.Line.rolff _root_.OAI.ExactDerandomization.Sub.decname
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

lemma xi : Function.Injective (@badge n) := by
   intro a b h
   have he1 : a.1.val=b.1.val:=by rw [← nr a.1.val,← nr b.1.val, show ncard a.1.val=ncard b.1.val from
                                                           congrArg Prod.fst h]
   exact Prod.ext (Subtype.ext he1) (by rw [← nr a.2,← nr b.2,show ncard a.2=ncard b.2 from congrArg Prod.snd h])
lemma xu : Function.Injective (@issued n) := by
   rintro ⟨v,w,t,r⟩ ⟨v',w',t',r'⟩ h
   unfold issued at h; simp only [Prod.mk.injEq] at h ⊢
   exact ⟨xi h.1,xi h.2.1,xi h.2.2,Subsingleton.elim ..⟩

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

lemma owner {x}(h:x∈spine n): ∃ s:Env n 0, enc (issued s)=x:=by
   obtain ⟨ht,he⟩:=mem_filter.1 h
   obtain ⟨hi,hf⟩:= of_decide_eq_true he
   obtain ⟨s,h⟩:= fill (dec x) hi
   exact ⟨s,by rw [h,hf]⟩
lemma columns {n:ℕ} [Fact n.Prime] (f:ℕ→ℝ):
   ∑ i∈spine n,f i=∑ s:Env n 0, f (enc (issued s)):=by
   classical
   symm
   refine sum_nbij (fun s:Env n 0=>enc (issued s)) (fun x _=>entry x) (fun s _ t _ h=>?_)
               (fun x hx=>by obtain ⟨s,h⟩:=owner hx; exact ⟨s,mem_univ _,h⟩) fun _ _=>rfl
   exact xu (by simpa using congrArg (fun a=> (dec a:Issue)) h)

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

lemma verified (x:Word) (s:Pool (p.n x)):
    p.qualify x (p.printid x s)= true ↔ (p.matter0 x).polls s:=by
    have he:= (Print.entry s)
    have hk:= (mem_filter.1 he).2
    change Print.publish (p.n x) (p.printid x s)=true at hk
    rw [qualify, Bool.and_eq_true,hk]
    simp only [true_and]
    unfold printid; rw [Wire.eq]
    change _=true ↔ hit (p.B x) (↑(p.matter0 x).i:ZMod (p.n x)) s.1
    rw [← camps]
    exact Print.shoots ..
lemma qualifyK:Kn p.qualify:=
    Print.both (Print.pubK p.nKn Kn.identity) (Print.shootK p.nKn p.BKn p.campK (Kn.unpack (α:=Issue)).left)

lemma numbers (x) (f:ℕ→ℕ):
   (↑(∑ i∈range (Print.pages (p.n x)),if p.qualify x i then f i else 0):ℝ)=
        ∑ s∈ univ.filter (fun s:Pool (p.n x)=> (p.matter0 x).polls s),(f (p.printid x s):ℝ) := by
   classical
   let n:=p.n x
   let : Fact n.Prime:=p.primed x
   let F i:= (↑(if p.qualify x i then f i else 0):ℝ)
   push_cast
   calc
      _ = ∑ i∈Print.spine n,F i := by
             rw [Print.spine,sum_filter]
             refine sum_congr rfl fun i _=> ?_
             unfold F qualify
             by_cases h: Print.publish (p.n x) i=true
             · simp [h,n]
             simp [h,n]
      _ = _:=by
          rw [Print.columns (n:=n),sum_filter]
          refine sum_congr rfl fun i hi=>?_
          unfold F
          change (↑(if p.qualify x (p.printid x i) then f (p.printid x i) else 0):ℝ)=_
          split <;> have ht:= p.verified x i <;> grind

lemma totalK (f:PT ℕ ℕ)(h:Kn f){α}[Wire α]: Kn (fun x (_:α)=> p.sumtop x (f x)):=by
   let g:PT (α × ℕ × ℕ) ℕ:= fun x a=> a.2.2+
                            (if p.qualify x a.2.1 then min 64 (f x a.2.1) else 0)
   have hg:Kn g:= Kn.next.right.add ((p.qualifyK.comp Kn.next.left).cond
                                        ((Kn.fix _).small (h.comp Kn.next.left)) (Kn.fix _))
   have hp (x a j):forNat (fun k v=>g x (a,k,v)) 0 j=
                   ∑ i∈range j, (if p.qualify x i then min 64 (f x i) else 0):=by
       induction j with
       | zero=> simp [forNat]
       | succ i ih=> rw [sum_range_succ,← ih]; rfl
   have ht:Kn (fun x (_:α)=> Print.pages (p.n x)):=Print.pagesK p.nKn
   simpa only [hp,sumtop] using Kn.stroll g _ (fun _ _=>0) _ hg ht (Kn.fix 0) (ht.times (Kn.fix 64)) (by
      intro x a B he
      rw [hp]
      apply le_trans (b:=∑ i∈range B,(64:ℕ))
      · exact sum_le_sum (fun i hi=>by split <;> omega)
      · simpa using Nat.mul_le_mul_right 64 he)

lemma witness0 (x): (p.census x:ℝ) = (univ.filter (fun s:Pool (p.n x)=> (p.matter0 x).polls s)).card:= by
   simpa only [census,sumtop,min_eq_right (show 1≤(64:ℕ) by omega),sum_const,nsmul_eq_mul,Nat.cast_one,mul_one] using p.numbers x (fun _=>1)
lemma positive0 (x):0 < p.census x:=by
   have h0:= (p.matter0 x).quorum
   have hz:= p.witness0 x
   have ht:p.census x=(univ.filter (fun s:Pool (p.n x)=>(p.matter0 x).polls s)).card:=by
        exact_mod_cast hz
   rwa [ht]

lemma countok (f:PT ℕ ℕ)(x) :
    p.sumtop x (f x)=p.sumtop x (f x) ∧
       ((p.sumtop x (f x):ℝ)/64) = (p.census x:ℝ)*(p.matter0 x).evidence (p.survey f x):=by
   refine ⟨rfl,?_⟩
   rw [p.witness0,← Matter.tally_eq]
   unfold survey
   rw [← sum_div]
   congr 1
   exact p.numbers x (fun v=> min 64 (f x v))

lemma zenK {n:PT ℕ ℕ} (h:Kn n) (x : Word → ℕ) (ht : n=fun w _=>x w):
   E (fun y _=> x y):= by
   rw [ht] at h
   exact h (E.const 0)
lemma censusK : E (fun x _=> p.census x):=
   zenK (p.totalK (α:=ℕ) _ (Kn.fix 1)) _ (by rfl)
lemma tallyK (f:PT ℕ ℕ)(h:Kn f) : E (fun x _=> p.sumtop x (f x)) :=
   zenK (p.totalK (α:=ℕ) _ h) _ rfl
lemma annK (f:PT ℕ ℕ)(h: Kn f): E (fun x _=> p.answer f x):=
        (p.censusK.mul (E.const 32)).ite_lt (p.tallyK f h) (E.const 1) (E.const 0)

lemma scale_cnv {t:ℚ}: (t ≤ (1:ℚ)/3 → (t:ℝ) ≤1/3) ∧ ((2:ℚ)/3≤ t → (2:ℝ)/3≤ t):= by
    constructor <;> intro h
    · have hp:(↑t:ℝ)≤ ↑((1:ℚ)/3):= Rat.cast_le.mpr h
      push_cast at hp; exact hp
    have hp:(↑((2:ℚ)/3):ℝ) ≤ (t:ℝ):= Rat.cast_le.mpr h
    push_cast at hp; exact hp
lemma certificate {t v:ℝ}{a b:ℕ} {h:Prop} (hp: -(1/8:ℝ)< t-v ∧ t-v<1/8)
    (h0:0<(a:ℝ)) (hx:(b:ℝ)/64=a*v) (ht:¬h→ t≤ 1/3) (hu:h → 2/3≤ t):
     a*32 < b ↔ h:=by
       constructor
       · intro hs
         by_contra hv
         have hr:=ht hv
         have he:(a:ℝ)*32 < b:=by exact_mod_cast hs
         nlinarith [hp.1,hp.2]
       intro hs
       have hz:=hu hs
       have hc:(a:ℝ)*32 < b:=by nlinarith [hp.1,hp.2]
       exact_mod_cast hc
theorem convince {A:Language}(hS:p.P.Space)(p1: p.w.Proof)(hv:6≤p.pad)
    (hm:p1.T.bank≤Est.box p.pad)
    (fo:PT ℕ ℕ)(he:Kn fo)
    (ha:∀ x (s:Pool (p.n x)),
       let m:= p.matter0 x
       m.polls s → |p.survey fo x s-m.oracleV s m.i|≤ 1/32)
    (hs:∀ x∈A, (2/3:ℚ) ≤ p.P.mach.acceptanceProbability x (p.P.clock x))
    (ht:∀ x, x∉A → p.P.mach.acceptanceProbability x (p.P.clock x) ≤ (1/3:ℚ)):
    A∈ L :=by
    apply (p.annK fo he).gives_L _
    intro x
    have hx:=(p.countok fo x).2
    have hp :=Matter.probes (p:=p1) (p.matter0 x) hS (p.prompts p1 hv hm x) (p.survey fo x) (ha x)
    let t:ℝ:=p.P.mach.acceptanceProbability x (p.P.clock x)
    let v:ℝ:=(p.matter0 x).evidence (p.survey fo x)
    change |t-v|<_ at hp
    rw [abs_lt] at hp
    let a:=p.census x
    let b:=p.sumtop x (fo x)
    have h1 :0<(a:ℝ):=by exact_mod_cast p.positive0 x
    change (b:ℝ)/_=↑a*v at hx
    change p.answer fo x≠0↔ _
    unfold answer; change (if a*32<b then _ else _)≠_ ↔ _
    suffices hh:a*32 < b ↔x ∈ A by simpa using hh
    apply certificate hp h1 hx ?_ ?_
    · intro hy; exact scale_cnv.1 (ht x hy)
    intro hy; exact scale_cnv.2 (hs x hy)

end
end Rock
end ExactDerandomization.Grain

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

namespace ExactDerandomization
open Analysis Relay Grain Hie Stage Net Umbra

/-- Every bounded-error probabilistic logspace language has a deterministic logspace decider. -/
theorem BPL_subset_L : BPL ⊆ L:=by
   classical
   intro A hA
   obtain ⟨q,w,h,M,h1,c,k,hc,hx⟩:= hA
   obtain ⟨cs,hz,hl⟩:=h1
   let P:Base.Source q w h:=⟨M,cs,c,k⟩
   obtain ⟨v,⟨p⟩⟩:= Wares.choose
   obtain ⟨m,hm⟩:= exists_nat_gt p.T.bank
   let r:Rock q w h:= ⟨P,v,max m 6⟩
   have he:6 ≤ r.pad:=le_max_right ..
   have hr:p.T.bank ≤ Est.box r.pad:=by
      have hh:m ≤ r.pad:=le_max_left ..
      have hp : (r.pad:ℝ) ≤ Est.box r.pad :=by have := Est.box_big r.pad;linarith
      refine (hm.trans_le (le_trans ?_ hp)).le; exact_mod_cast hh
   have ht:r.P.Space:=hl
   obtain ⟨f,hf,hQ⟩:= fixed_precision_estimator r p he hr ht
   apply r.convince ht p he hr f hf (fun x s _=> hQ x s)
   · intro x; exact (hx x).2.1
   intro x; exact (hx x).2.2

/-- Deterministic, one-sided randomized, and two-sided randomized logarithmic space coincide. -/
theorem exact_logarithmic_space_derandomization_oai :
     L=RL ∧ RL=BPL:=by
   have ht:= RL_subset_BPL.trans BPL_subset_L
   exact ⟨Set.Subset.antisymm L_subset_RL ht,
                           Set.Subset.antisymm RL_subset_BPL (BPL_subset_L.trans L_subset_RL)⟩

end ExactDerandomization

end

end OAI
end

theorem solution : type_of% @OAI.ExactDerandomization.exact_logarithmic_space_derandomization_oai := @OAI.ExactDerandomization.exact_logarithmic_space_derandomization_oai
