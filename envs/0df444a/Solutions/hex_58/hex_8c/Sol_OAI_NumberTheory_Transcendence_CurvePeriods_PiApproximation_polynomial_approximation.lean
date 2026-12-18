-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T22:26:09.558731+00:00
-- url     : https://prove2.me/submissions/fed2064d-4677-438b-adfa-044a84d56b19

import Lean
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.GaussNorm
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Constructible
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Irreducible
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.UnitInterval
import Definitions.hex_24.hex_9d.Def_OAIQ847CP010
import Definitions.hex_49.hex_2b.Def_OAIQ847CP019
import Theorems.hex_c7.hex_71.Thm_OAI_NumberTheory_Transcendence_CurvePeriods_Approx_PiTranscendental_assembled_q847
import Theorems.hex_ab.hex_78.Thm_OAI_NumberTheory_Transcendence_CurvePeriods_ArcPrimitivesGenerate_assembled_q847
import Theorems.hex_68.hex_b7.Thm_OAI_NumberTheory_Transcendence_CurvePeriods_FrameTransfer_assembled_q847
import Theorems.hex_f3.hex_62.Thm_OAI_NumberTheory_Transcendence_CurvePeriods_GateKeyFromArm_assembled_q847
import Theorems.hex_e9.hex_d0.Thm_OAI_NumberTheory_Transcendence_CurvePeriods_Reduction_assembled_q847

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Galois
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute Galois groups

`GQ` is the Galois group of the algebraic numbers inside `ℂ`, with its Krull topology.
`GK K` is the subgroup fixing the algebraic numbers in a field `K` inside `ℂ`.

This file provides a few reusable lemmas about the topology and a convenience API for the
interaction between `IntermediateField ℚ ℂ` and `IntermediateField ℚ qbar`.

For the `.instances` diamond between the `Algebra ℚ _` instances on intermediate fields,
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom` may help.
-/

section
noncomputable section

open IntermediateField Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.Transcendence

/-! ### The Krull topology -/

/-! ### Global groups -/

variable (K : IntermediateField ℚ ℂ)

/-! ### Number fields inside `ℂ` -/

section Finite

variable [NumberField K]

theorem index_GK : (GK K).index = Module.finrank ℚ K :=
  ((equivQPart K).toLinearEquiv.finrank_eq.trans
    (IntermediateField.finrank_eq_fixingSubgroup_index qbar (qPart K))).symm

instance finiteIndex_GK : (GK K).FiniteIndex where
  index_ne_zero := by rw [index_GK]; exact Module.finrank_pos.ne'

end Finite

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_JetMat
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrices on jets

`jetMat` is multiplication by a power series matrix on finite jets. `translateMat` records
Taylor coefficients of a polynomial at a new center. Matrices act from the left throughout.
These will be the building blocks for continuation gates on curves.
-/

section

noncomputable section
namespace OAI.NumberTheory.Transcendence

open scoped Kronecker
variable {α β γ R S : Type*}

section jetMat
open PowerSeries

variable [Semiring R]

variable (n : ℕ) (f : Matrix α β R⟦X⟧)

theorem jetMat_apply (i j) : jetMat n f i j =
    if (j.2 : ℕ) ≤ i.2 then coeff ((i.2 : ℕ) - j.2) (f i.1 j.1) else 0 :=
  coeff_mul_X_pow' ..

theorem jetMat_apply' (i j) :
    jetMat n f i j = coeff i.2 (f i.1 j.1 * X ^ (j.2 : ℕ)) := rfl

theorem jetMat_map [Semiring S] (φ : R →+* S) :
    jetMat n (f.map (PowerSeries.map φ)) = (jetMat n f).map φ := by
  ext
  simp [jetMat_apply, apply_ite φ]

theorem jetMat_C (g : Matrix α β R) :
    jetMat n (g.map PowerSeries.C) = g ⊗ₖ 1 := by
  ext
  simp [jetMat, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Matrix.one_apply,
    Fin.ext_iff]

@[simp] theorem jetMat_one [DecidableEq α] :
    jetMat n (1 : Matrix α α R⟦X⟧) = 1 := by
  simpa [Matrix.one_kronecker_one] using jetMat_C n (1 : Matrix α α R)

theorem coeff_mul_jet (i : Fin n) (p q : R⟦X⟧) :
    coeff i (p * q) =
      ∑ j : Fin n, coeff i (p * X ^ (j : ℕ)) * coeff j q := by
  rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun j => coeff i (p * X ^ j) * coeff j q)]
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono i.isLt) ?_ ?_
  · intro j hj
    have hij : ¬ j ≤ i.val := by simpa using (Finset.mem_sdiff.mp hj).2
    rw [coeff_mul_X_pow', ite_eq_right hij, zero_mul]
  · intro j hj
    rw [coeff_mul_X_pow', ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rfl

theorem jetMat_mul [Fintype β] (g : Matrix β γ R⟦X⟧) :
    jetMat n (f * g) = jetMat n f * jetMat n g := by
  ext
  simp only [jetMat_apply', Matrix.mul_apply, Finset.sum_mul, map_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, coeff_mul_jet n]

end jetMat

section translateMat
variable [CommSemiring R]
open Polynomial

variable (m n : ℕ) (a : R)

theorem translateMat_zero_apply (i j) :
    translateMat m n (0 : R) i j = if i.val = j.val then 1 else 0 := by
  simp [translateMat, coeff_X_pow]

@[simp] theorem translateMat_zero : translateMat m m (0 : R) = 1 := by
  ext
  simp [translateMat_zero_apply, Matrix.one_apply, Fin.ext_iff]

end translateMat

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_MvPolynomial_Coefficient
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficient extraction in multi-index order -/

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

theorem coeff_map_apply {T : Type*} [CommSemiring T] (f : R →+* T)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m

theorem coeff_C_mul_apply (m : σ →₀ ℕ) (a : R) (p : MvPolynomial σ R) :
    coeff m (C a * p) = a * coeff m p :=
  coeff_C_mul m a p

theorem coeff_X_mul_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ)
    (p : MvPolynomial σ R) :
    coeff m (X i * p) = if i ∈ m.support then coeff (m - Finsupp.single i 1) p else 0 :=
  coeff_X_mul' m i p

end MvPolynomial
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_MvPolynomial_Norm
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# ℓ¹ norm of a multivariate polynomial

* `open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm` puts the norm `∑ d, ‖coeff d p‖` on polynomials
  over a (semi)normed commutative ring.
* `MvPolynomial.l1 v r` is the ring seminorm `∑ d, v (coeff d p) * r^d` for any seminorm `v`
  on coefficients and nonnegative polyradius `r`.

Tip: when using nested polynomial rings, `set_option maxSynthPendingDepth 4` (or larger as
needed) helps avoid mysterious unification failures from nested typeclass synthesis
(polynomial types have instance parameters).
-/

section

noncomputable section

open scoped NNReal

namespace MvPolynomial

variable {σ R : Type*}

section Radius

variable (r : σ → ℝ≥0)

lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..

end Radius

end MvPolynomial

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm

open MvPolynomial

variable {σ R : Type*}

variable [SeminormedCommRing R]

scoped instance instNormOneClassMvPolynomial_solutions [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one

end OAI.NumberTheory.Transcendence.MvPolynomialNorm
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arcs — a shared path packet for the continuation constructions

This file defines `Available`, a key lemma target used both in the proof
of the drive (arithmetic path shifts) and for sharp approximation
(loop gates). It concerns transport along **one path** and makes no
reference to the applications. As in the analytic continuation lemma,
parameters can grow simultaneously and polynomial savings are explicit;
the fixed constants need not be effective.

* `Transition`: top level data, like the path transfer and the menu
  of all monodromy-translated path transfers at each embedding.
* `Realization`: scalar arithmetic Cauchy matrix, with the analytic
  continuation conclusion after coupling to any polynomial register
  using two endpoint series.
* `Available`: existence with costs; see end of file.

All matrices act on columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix Groups MatrixApprox
open scoped Kronecker MvPolynomialNorm

/-! ## Auxiliary lifts into a triple tensor product -/

section Tensor

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable {I J K I' J' K' : Type*}

variable {J'' K'' : Type*}

lemma onLast_apply [DecidableEq I] (M : Matrix (J × K) (J' × K') R)
    (i : (I × J) × K) (j : (I × J') × K') :
    onLast I M i j =
      if i.1.1 = j.1.1 then M (i.1.2,i.2) (j.1.2,j.2) else 0 := by
  simp [onLast, one_apply]

lemma onLast_mul [DecidableEq I] [Fintype I] [Fintype J'] [Fintype K']
    (M : Matrix (J × K) (J' × K') R)
    (N : Matrix (J' × K') (J'' × K'') R) :
    onLast I (M * N) = onLast I M * onLast I N := by
  simp [onLast, reindex_apply, submatrix_mul_equiv, ← mul_kronecker_mul]

lemma map_onLast [DecidableEq I] (f : R →+* S)
    (M : Matrix (J × K) (J' × K') R) :
    (onLast I M).map f = onLast I (M.map f) := by
  ext
  simp [onLast_apply, apply_ite f]

lemma onSides_apply [DecidableEq I] (M : Matrix (J × K) (J' × K') R)
    (i : (J × I) × K) (j : (J' × I) × K') :
    onSides I M i j =
      if i.1.2 = j.1.2 then M (i.1.1,i.2) (j.1.1,j.2) else 0 := by
  simp [onSides, onLast_apply]

end Tensor

end OAI.NumberTheory.Transcendence.Arc
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Adelic_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logsAff_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logs_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.mean_arch _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic averaging by embeddings

For algebraic K/ℚ, `Emb K` indexes places with multiplicities: all embeddings at
infinity and at each rational prime. We use embeddings rather than places so one
may work in a fixed normed, algebraically closed field (`closureAt`; also its completion
`completedAt`) for each rational place. In particular finite restriction only
needs counting embeddings.

`Emb.mean K` integrates real place costs with the usual height normalization,
without having to keep track of number field of definition. It is positive on data
dominated by a summable function downstairs on places of ℚ (`Emb.light`).
We only need finite additivity and agreement on number fields.
We use no σ-additivity, to allow arbitrary bounded functions on embeddings over
a rational place without measurability hypotheses. Nor do we assume any Galois
invariance on such arbitrary functions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

section

attribute [local instance] primes_fact

namespace Emb

variable {K L : Type*} [Field K] [Field L] (v : Emb K)

lemma arch_add (a b : ℝ) : v.arch (a + b) = v.arch a + v.arch b := by
  unfold arch
  split <;> simp

end Emb

end

end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Adelic_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic properties of adèlic embeddings and mean

* `light` calculus: the class of place costs dominated by summable functions of
  the place downstairs.
* `light.hasSum`: the global mean is the sum of local means on that class.
* `mean_mono`: monotonicity on that class.
* `mean_arch` and more generally mean of costs supported at one rational place.
* `mean_comap`: mean of a restriction from a number field.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

variable {K L : Type*} [Field K] [Field L]

section

variable [CharZero K] [CharZero L] [Algebra.IsAlgebraic ℚ L]

lemma comap_surjective (i : K →+* L) : Function.Surjective (comap i) := by
  rintro ⟨p, σ⟩
  obtain ⟨τ, ht⟩ := exists_comp_eq i σ
  exact ⟨⟨p, τ⟩, congrArg (mk p) ht⟩

end

/-! ## Domination -/

section

variable {ι : Type*} {f g : Emb K → ℝ}

lemma light.comp_base {g : Option Nat.Primes → ℝ} (hg : Summable g) :
    light (fun v : Emb K ↦ g v.base) :=
  ⟨_, hg.abs, fun _ ↦ le_rfl⟩

lemma light_zero : light (fun _ : Emb K ↦ (0 : ℝ)) := light.comp_base summable_zero

lemma light_sum {s : Finset ι} {f : ι → Emb K → ℝ} (h : ∀ i ∈ s, light (f i)) :
    light (fun v ↦ ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact light_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun _ hi ↦ h _ (Finset.mem_insert_of_mem hi)))

end

/-! ## Positivity of the mean -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}

variable {f g : Emb K → ℝ}

lemma contribution_le_mean (p : Option Nat.Primes) (hf : light f) (h : ∀ v, 0 ≤ f v) :
    contribution p f ≤ mean K f :=
  le_hasSum hf.hasSum _ (fun _ _ ↦ contribution_nonneg hf h)

/-! Linearity lemmas in lambda style -/

lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → Emb K → ℝ) :
    mean K (fun v ↦ ∑ i ∈ s, f i v) = ∑ i ∈ s, mean K (f i) := by
  simp only [← map_sum, ← Finset.sum_apply]

end

/-! ## Embeddings specified into completed fields -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
* `Place.Completion` wraps the completion at `abv`. Use `algebraMap` for the
  embedding (`norm_algebraMap`).
-/

section
noncomputable section

-- APIs intended for uniform use over number fields


open NumberField IsDedekindDomain
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

variable {K}
variable {L : Type*} [Field L] [NumberField L]

variable {p : ℕ}

namespace Place

variable (v : Place K)

lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos

lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Value
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fin_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.inf_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qFinPlace_resPrime _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Pullback, uniqueness, integral elements, finite support.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}

namespace FinPlace

variable (v : FinPlace K)

lemma abv_eq_step {x : K} (hx : x ≠ 0) :
    v.abv x = v.step ^ log (v.valuation K x) := by
  rw [abv_eq_val, ← valToReal_exp, exp_log (by simpa)]

lemma abv_le_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x ≤ v.step ^ n ↔ v.valuation K x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.le_iff_le]

lemma exists_abv_eq_step_zpow (n : ℤ) : ∃ x, v.abv x = v.step ^ n := by
  simp_rw [abv_eq_step_zpow_iff]
  exact v.valuation_surjective K _

lemma mem_pow_iff (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.abv (x:K) ≤ v.step ^ (-(n:ℤ)) := by
  rw [abv_le_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]

lemma isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, ?_⟩
  intro h
  have hval : ∀ v : FinPlace K, v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property

end FinPlace

namespace Place

variable (v : Place K)

lemma abv_injective : Function.Injective (abv (K := K)) :=
  fun v w h => (v.isEquiv_iff_eq w).mp (h ▸ AbsoluteValue.IsEquiv.rfl)

lemma ext {v w : Place K} (h : ∀ x, v.abv x = w.abv x) : v = w :=
  abv_injective (AbsoluteValue.ext h)

@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  ext (by simp)

open Filter

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Padic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite places, embeddings and completions

* `PPlace.ofHom` for an embedding into any ultrametric field over ℚ_p.
* Normed ℚ_p-algebra and finite dimensionality.
* Local-global correspondence of embeddings.
* `PPlace.finrank` and `PPlace.card_fiber` both giving the degree `e f`,
  proved by applying the norm to a generator of a principal power of a
  prime ideal.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace PPlace

variable (p : ℕ) [Fact p.Prime]
variable {F : Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]

variable {p}

variable (v : PPlace K p)

lemma norm_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) (y) : ‖τ y‖ = ‖y‖ := by
  refine v.place.denseRange_algebraMap.induction_on y ?_ ?_
  · exact isClosed_eq (v.continuous_algHom τ).norm continuous_norm
  · intro x
    rw [Place.norm_algebraMap]
    exact (ofHom_eq_iff _ _).mp (v.ofHom_restrict τ) x

lemma ofHom_postcomp {F' : Type*} [NormedField F'] [NormedAlgebra ℚ_[p] F']
    [IsUltrametricDist F'] (σ : K →+* F) (f : F →ₐ[ℚ_[p]] F') :
    ofHom p (f.toRingHom.comp σ) = ofHom p σ := by
  let u := ofHom p σ
  let τ := f.comp (u.extension σ rfl)
  have : f.toRingHom.comp σ = τ.toRingHom.comp (algebraMap K _) := by
    ext x
    change f (σ x) = f (u.extension σ _ _)
    rw [extension_apply]
  rw [this]
  exact u.ofHom_restrict τ

lemma ofHom_eq_iff_exists_aut [Normal ℚ_[p] F] (σ τ : K →+* F) :
    ofHom p σ = ofHom p τ ↔ ∃ g : Gal(F/ℚ_[p]), ∀ x, g (σ x) = τ x := by
  refine ⟨fun h => ?_, ?_⟩
  · let u := ofHom p τ
    let a := u.extension σ h
    let b := u.extension τ rfl
    let : Algebra u.place.Completion F := a.toRingHom.toAlgebra
    let : IsScalarTower ℚ_[p] u.place.Completion F :=
      IsScalarTower.of_algebraMap_eq (fun x => (a.commutes x).symm)
    let f := b.liftNormal F
    refine ⟨AlgEquiv.ofBijective f (AlgHom.normal_bijective _ _ _ _), fun x => ?_⟩
    have e := b.liftNormal_commutes F (algebraMap K _ x)
    change f (a _) = b _ at e
    rw [show a _ = σ x from u.extension_apply .., show b _ = τ x from u.extension_apply ..] at e
    exact e
  · rintro ⟨g,h⟩
    rw [show τ = g.toAlgHom.toRingHom.comp σ from (RingHom.ext h).symm,
      ofHom_postcomp]

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Product
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.localMean_const _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logsAff_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logs_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.mean_arch _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fin_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.inf_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Identifying weighted sums with the adelic mean.
-/

section
noncomputable section


open NumberField
open scoped Classical BigOperators

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open Function

namespace Emb

attribute [local instance] primes_fact

lemma place_comap (f : K →+* L) (σ : Emb L) :
    (σ.comap f).place = σ.place.comap f :=
  Place.ext (by simp)

lemma place_surjective : Surjective (place (K := K)) := by
  intro v
  have h := card_place_fiber v
  have : 0 < _ := h.symm ▸ v.deg_pos
  obtain ⟨σ⟩ := (Nat.card_pos_iff.mp this).1
  exact ⟨_, σ.property⟩

variable {E : Type*} [Field E]

variable [CharZero E] [Algebra.IsAlgebraic ℚ E]

lemma mean_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean K (fun σ => f σ.place) = ∑ᶠ v, v.weight * f v :=
  mean_comp_place (RingHom.id K) f hf

end Emb

namespace Place

lemma hasFiniteSupport_comap (i : K →+* L) {M : Type*} [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun w : Place L => f (w.comap i)) :=
  hf.preimage' fun v _ => finite_comap i v

lemma weighted_comap (i : K →+* L) {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ w : Place L, w.weight * f (w.comap i)) = ∑ᶠ v, v.weight * f v := by
  rw [← Emb.mean_comp_place i f hf]
  simp_rw [Emb.place_comap]
  exact (Emb.mean_place _ (hasFiniteSupport_comap i hf)).symm

lemma sum_weight_comap [DecidableEq (Place K)] (i : K →+* L) (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have hf : HasFiniteSupport (fun u => if u = v then (1 : ℝ) else 0) :=
    (Set.finite_singleton v).subset fun u hu =>
      of_not_not fun h => hu (ite_eq_right (show u ≠ v from h))
  have hh := weighted_comap i hf
  rw [finsum_eq_single (fun v' : Place K => _) v (by intros; simp_all)] at hh
  simpa [mul_ite] using hh

lemma sum_weight_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  simpa [Finset.expect_const] using (Emb.expect_place b (fun _ : Place K => 1)).symm

lemma weight_le_one (v : Place K) : v.weight ≤ 1 := by
  rw [← sum_weight_base K v.base]
  refine le_trans ?_ (single_le_finsum v ?_ ?_)
  · simp
  · exact (finite_base K v.base).subset fun u hu => of_not_not fun h => hu (ite_eq_right h)
  · intro u
    split
    · exact u.weight_pos.le
    · exact le_rfl

lemma deg_le_finrank (v : Place K) : v.deg ≤ Module.finrank ℚ K := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact_mod_cast (div_le_one hd).mp v.weight_le_one

@[simp] lemma rat_deg (v : Place ℚ) : v.deg = 1 :=
  Nat.le_antisymm (by simpa using v.deg_le_finrank) v.deg_pos

@[simp] lemma rat_weight (v : Place ℚ) : v.weight = 1 := by simp [weight]

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Logs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local estimates and the product formula for embeddings

We use bounds of the form `v.abv x ≤ exp a` (rather than `log (v.abv x) ≤ a`,
to avoid problems at zero). This file gives elementary ways of combining
such bounds, and introduces local contributions to height.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

open Real
variable {K L ι : Type*} [Field K] [Field L] (v : Emb K)

/-! ## Local estimates -/

section

variable {x y : K} {a b : ℝ}

lemma abv_mul_le (hx : v.abv x ≤ exp a) (hy : v.abv y ≤ exp b) :
    v.abv (x * y) ≤ exp (a + b) := by
  rw [map_mul, exp_add]
  exact mul_le_mul hx hy (v.abv.nonneg _) (exp_pos _).le

lemma abv_prod_le {s : Finset ι} {f : ι → K} {g : ι → ℝ}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp (g i)) :
    v.abv (∏ i ∈ s, f i) ≤ exp (∑ i ∈ s, g i) := by
  rw [map_prod, exp_sum]
  exact Finset.prod_le_prod (fun _ _ ↦ v.abv.nonneg _) h

lemma abv_sum_le {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp a) :
    v.abv (∑ i ∈ s, f i) ≤ exp (v.arch (log s.card) + a) :=
  v.abv_sum_le_of_card (le_exp_log _) h

lemma abv_intCast_of_base (hv : v.base = none) (z : ℤ) : v.abv z = |(z : ℝ)| := by
  rcases v with ⟨_ | p, σ⟩
  · change ‖(σ z : ℂ)‖ = _
    rw [map_intCast]
    exact Complex.norm_intCast z
  · cases hv

end

/-! ## Product formula and integrality -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

lemma isIntegral_iff (a : K) :
    IsIntegral ℤ a ↔ ∀ v : Emb K, v.base ≠ none → v.abv a ≤ 1 := by
  refine ⟨fun ha v hv ↦ abv_le_one_of_isIntegral (v.isNonarchimedean hv) ha, fun h ↦ ?_⟩
  let x : Unit → K := fun _ ↦ a
  let F := jointField x
  have : NumberField F := numberField_jointField (Set.finite_range x)
  let y : F := jointRep x ()
  let i := algebraMap F K
  suffices hy : IsIntegral ℤ y from hy.map i.toIntAlgHom
  refine (FinPlace.isIntegral_iff y).mpr fun w ↦ ?_
  obtain ⟨v, hv⟩ := place_surjective (Place.fin w)
  obtain ⟨v, rfl⟩ := comap_surjective i v
  rw [← Place.abv_fin, ← hv, place_abv]
  apply h v
  rw [← base_comap i, ← base_place, hv]
  exact Option.some_ne_none _

end

/-! ## Local contributions -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Budget
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height budgets and denominators in number fields

* `Place.logHeight_eq`: rewrite Mathlib's logarithmic height per degree as
  a sum with the absolute weights.
* `Place.exists_denominator'`: simultaneous archimedean and denominator
  bounds for a tuple.
-/

section
noncomputable section


open NumberField Function Filter
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

variable (v : Place K)

lemma abvMax_nonneg (x : ι → K) : 0 ≤ v.abvMax x :=
  Real.iSup_nonneg (fun _ => v.abv.nonneg _)

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of algebraic numbers

* `{projectiveHeight,affineHeight,height}_map`: invariance under embeddings.
* `{projectiveHeight,affineHeight,height}_eq`: computation in any number field via
  Mathlib.
* `Emb.mean_logs`, `Emb.mean_logsAff`: mean local logs.
* `Emb.{projectiveHeight,affineHeight}_le`: height upper bounds via light
  majorants.
* `exists_nat_denom`, `Emb.abv_le`: denominator and (any-place) norm upper
  bounds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
variable {ι K L : Type*} [Field K] [Field L]

section

variable [CharZero K] {x : ι → K}

variable [CharZero L] {F : Type*} [FunLike F K L] [RingHomClass F K L]

lemma affineHeight_map (f : F) (x : ι → K) :
    affineHeight (fun i ↦ f (x i)) = affineHeight x := by
  unfold affineHeight
  rw [← projectiveHeight_map f]
  refine congrArg projectiveHeight (funext ?_)
  rintro (_ | i)
  · exact (map_one f).symm
  · rfl

end

/-! ## Mean logs -/

/-! ## Local bounds and denominators -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_NF
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauges over number fields

* `Place K` as a Gauge system.
* Interface (`MinkowskiLaws`) for adelic minima and counts.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical

universe u v

variable {K : Type u} [Field K] [NumberField K]

theorem mean_place (f : Place K → ℝ) :
    mean f = ∑ᶠ w, w.weight * f w := rfl

variable {V : Type v}

theorem mem_ball {g : Place K → V → ℝ} {t : ℝ} {x : V} :
    x ∈ ball g t ↔ ∀ w, g w x ≤ exp (arch w t) := Iff.rfl

variable [AddCommGroup V] [Module K V]

variable (K)

theorem spanLoss_nonneg : 0 ≤ spanLoss K := le_max_left ..

theorem fieldLoss_ge : 100 ≤ fieldLoss K :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (spanLoss_nonneg _)

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.frameCost_self _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Basic gauge calculus
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*}

/-! ## Archimedean losses -/

lemma arch_eq {v : P} (h : IsArch v) (c : ℝ) : arch v c = c := ite_eq_left h

lemma arch_eq_zero {v : P} (h : ¬IsArch v) (c : ℝ) : arch v c = 0 := ite_eq_right h

lemma arch_add (v : P) (a b : ℝ) : arch v (a + b) = arch v a + arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]

lemma arch_const_mul (v : P) (a b : ℝ) : arch v (a * b) = a * arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]

/-! ## Light functions -/

export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)

section

variable [Laws P] {f g : P → ℝ}

lemma light_zero : Light (fun _ : P => 0) := by
  simpa using (light_arch (P := P) 0)

lemma Light.mono (hg : Light g) (h : ∀ v, |f v| ≤ |g v|) : Light f :=
  Laws.light_of_le hg h

lemma Light.add (hf : Light f) (hg : Light g) : Light fun v => f v + g v :=
  Laws.light_add hf hg

lemma Light.const_mul (c : ℝ) (hf : Light f) : Light fun v => c * f v :=
  Laws.light_mul c hf

lemma Light.abs (hf : Light f) : Light fun v => |f v| :=
  hf.mono (fun _ => (abs_abs _).le)

lemma Light.neg (hf : Light f) : Light fun v => - f v :=
  hf.mono (fun _ => (abs_neg _).le)

lemma Light.sub (hf : Light f) (hg : Light g) : Light fun v => f v - g v := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma light_squeeze {h : P → ℝ} (hf : Light f) (hg : Light g)
    (hl : ∀ v, f v ≤ h v) (hr : ∀ v, h v ≤ g v) : Light h := by
  apply (hf.abs.add hg.abs).mono
  intro v
  rw [abs_of_nonneg (by positivity : 0 ≤ |f v| + |g v|), abs_le]
  exact ⟨le_trans (by linear_combination abs_nonneg (g v) + neg_le_abs (f v)) (hl v),
    (hr v).trans (by linear_combination abs_nonneg (f v) + le_abs_self (g v))⟩

lemma mean_zero : mean (fun _ : P => 0) = 0 := by simpa using (mean_arch (P := P) 0)

lemma mean_neg (hf : Light f) : mean (fun v => -f v) = -mean f := by
  simpa using mean_mul (-1) hf

lemma mean_sub (hf : Light f) (hg : Light g) :
    mean (fun v => f v - g v) = mean f - mean g := by
  simp only [sub_eq_add_neg]
  rw [mean_add hf hg.neg, mean_neg hg]

end

theorem Light.hasMean {f : P → ℝ} (hf : Light f) : HasMean f (mean f) := ⟨hf, rfl⟩

section

variable [Laws P] {f g : P → ℝ} {a b : ℝ}

theorem HasMean.le (hf : HasMean f a) (hg : HasMean g b)
    (h : ∀ v, f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact mean_mono hf.light hg.light h

theorem hasMean_arch (c : ℝ) : HasMean (fun v : P => arch v c) c :=
  ⟨light_arch c, mean_arch c⟩

theorem hasMean_log (x : K) : HasMean (fun v : P => log (abv v x)) 0 :=
  ⟨light_log _, product_formula _⟩

theorem hasMean_zero : HasMean (fun _ : P => 0) 0 := ⟨light_zero, mean_zero⟩

theorem HasMean.add (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, by rw [mean_add hf.light hg.light, hf.eq, hg.eq]⟩

theorem HasMean.sub (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v - g v) (a - b) :=
  ⟨hf.light.sub hg.light, by rw [mean_sub hf.light hg.light, hf.eq, hg.eq]⟩

theorem HasMean.const_mul (c : ℝ) (hf : HasMean f a) :
    HasMean (fun v => c * f v) (c * a) :=
  ⟨hf.light.const_mul c, by rw [mean_mul c hf.light, hf.eq]⟩

theorem hasMean_sum {s : Finset ι} {f : ι → P → ℝ} {m : ι → ℝ}
    (h : ∀ i ∈ s, HasMean (f i) (m i)) :
    HasMean (fun v => ∑ i ∈ s, f i v) (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (hasMean_zero (P := P))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih (fun _ hj => h _ (by simp [hj])))

lemma light_sum {s : Finset ι} {f : ι → P → ℝ}
    (h : ∀ i ∈ s, Light (f i)) : Light (fun v => ∑ i ∈ s, f i v) :=
  (hasMean_sum (fun i hi => (h i hi).hasMean)).light

lemma exists_light_bound [Finite ι] {f : ι → P → ℝ}
    (h : ∀ i, Light (f i)) :
    ∃ g, Light g ∧ (∀ v, 0 ≤ g v) ∧ ∀ v i, f i v ≤ g v := by
  cases nonempty_fintype ι
  refine ⟨_, light_sum (s := Finset.univ) (fun i _ => (h i).abs),
    fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun v i => ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |f j v|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

end

/-! ## Local seminorms -/

theorem isSeminorm_abv (v : P) : IsSeminorm v (abv v) where
  nonneg := (abv v).nonneg
  add_le := (abv v).add_le
  smul := map_mul (abv v)
  nonarch := System.nonarch v

variable {v : P}

namespace IsSeminorm

variable {g : V → ℝ} (hg : IsSeminorm v g)
include hg

theorem map_zero : g 0 = 0 := by simpa using hg.smul 0 0

theorem map_neg (x : V) : g (-x) = g x := by simpa using hg.smul (-1) x

theorem sub_le (x y : V) : g (x - y) ≤ g x + g y := by
  simpa only [sub_eq_add_neg, hg.map_neg] using hg.add_le x (-y)

theorem comp (f : W →ₗ[K] V) : IsSeminorm v (fun x => g (f x)) where
  nonneg _ := hg.nonneg _
  add_le x y := by rw [map_add]; exact hg.add_le ..
  smul a x := by rw [map_smul, hg.smul]
  nonarch hv x y := by simp only [map_add]; exact hg.nonarch hv _ _

theorem scale {c : ℝ} (hc : 0 ≤ c) : IsSeminorm v (fun x => c * g x) where
  nonneg x := mul_nonneg hc (hg.nonneg x)
  add_le x y := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hg.add_le ..) hc
  smul a x := by rw [hg.smul, mul_left_comm]
  nonarch hv x y := by
    beta_reduce
    rw [← mul_max_of_nonneg _ _ hc]
    exact mul_le_mul_of_nonneg_left (hg.nonarch hv _ _) hc

theorem sum_le (s : Finset ι) (f : ι → V) :
    g (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hg.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hg.add_le ..).trans (add_le_add le_rfl ih)

theorem sum_bound_nonarch (hv : ¬IsArch v) {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) : g (∑ i ∈ s, f i) ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [hg.map_zero] using hC
  exact ((hg.nonarch hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

theorem sum_bound {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) :
    g (∑ i ∈ s, f i) ≤ exp (arch v (log s.card)) * C := by
  by_cases hv : IsArch v
  · refine (hg.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [arch_eq hv, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) hC
  · simpa only [arch_eq_zero hv, exp_zero, one_mul] using hg.sum_bound_nonarch hv hC h

theorem sum_bound' [Fintype ι] {f : ι → V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, g (f i) ≤ C) :
    g (∑ i, f i) ≤ exp (arch v (log (Fintype.card ι))) * C :=
  hg.sum_bound hC (fun i _ => h i)

end IsSeminorm

theorem isSeminorm_iSup {g : ι → V → ℝ} (hg : ∀ i, IsSeminorm v (g i))
    (hb : ∀ x, BddAbove (Set.range (fun i => g i x))) :
    IsSeminorm v (fun x => ⨆ i, g i x) := by
  have h0 (x : V) : 0 ≤ ⨆ i, g i x := iSup_nonneg fun i => (hg i).nonneg x
  refine ⟨h0, fun x y => Real.iSup_le ?_ (add_nonneg (h0 _) (h0 _)),
    fun a x => ?_, fun hv x y => Real.iSup_le ?_ ((h0 _).trans (le_max_left ..))⟩
  · exact fun i => ((hg i).add_le x y).trans (add_le_add (le_ciSup (hb x) i) (le_ciSup (hb y) i))
  · rw [mul_iSup_of_nonneg ((abv v).nonneg _)]
    exact iSup_congr (fun i => (hg i).smul a x)
  · exact fun i => ((hg i).nonarch hv x y).trans (max_le_max (le_ciSup (hb x) i) (le_ciSup (hb y) i))

/-! ## Local gauges -/

namespace IsGauge

variable {g : V → ℝ} (hg : IsGauge v g)
include hg

theorem zero_iff (x : V) : g x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact hg.map_zero⟩
  by_contra hx
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨C, hc⟩ := hg.bound f
  specialize hc x
  norm_num [h, hf] at hc

theorem pos {x : V} (hx : x ≠ 0) : 0 < g x :=
  (hg.nonneg _).lt_of_ne' ((hg.zero_iff _).not.mpr hx)

theorem bound_exp (f : V →ₗ[K] K) : ∃ c : ℝ, ∀ x, abv v (f x) ≤ exp c * g x := by
  obtain ⟨C, h⟩ := hg.bound f
  exact ⟨log C, fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_exp_log _) (hg.nonneg _))⟩

theorem bound_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ c : ℝ, ∀ x i, abv v (f i x) ≤ exp c * g x := by
  choose c h using fun i => hg.bound_exp (f i)
  obtain ⟨d, hd⟩ := (Set.finite_range c).bddAbove
  exact ⟨d, fun x i => (h i x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| hd <| Set.mem_range_self i) (hg.nonneg _))⟩

theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    IsGauge v (fun x => g (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨hg.toIsSeminorm.comp _, fun l => ?_⟩
  obtain ⟨C, h⟩ := hg.bound (l.comp r)
  refine ⟨C, fun x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h (f x)

theorem of_le {h : V → ℝ} (hh : IsSeminorm v h) (C : ℝ)
    (hC : ∀ x, g x ≤ C * h x) : IsGauge v h := by
  refine ⟨hh, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp f
  refine ⟨exp c * C, fun x => (hc x).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _) (exp_pos _).le

theorem scale {c : ℝ} (hc : 0 < c) : IsGauge v (fun x => c * g x) :=
  hg.of_le (hg.toIsSeminorm.scale hc.le) (c⁻¹) (fun _ => (inv_mul_cancel_left₀ hc.ne' _).symm.le)

end IsGauge

/-! ## Global gauges -/

namespace Good

variable {g : P → V → ℝ} (hg : Good g)
include hg

theorem isGauge (v) : IsGauge v (g v) := by
  refine ⟨hg.seminorm v, fun f => ?_⟩
  obtain ⟨E, -, h⟩ := hg.lower f
  exact ⟨_, h v⟩

theorem nonneg (v) (x) : 0 ≤ g v x := (hg.seminorm v).nonneg x

theorem pos (v) {x} (hx : x ≠ 0) : 0 < g v x := (hg.isGauge v).pos hx

theorem map_zero (v) : g v 0 = 0 := (hg.seminorm v).map_zero

theorem smul (v) (a : K) (x) : g v (a • x) = abv v a * g v x :=
  (hg.seminorm v).smul ..

theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    Good (fun v x => g v (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨fun v => (hg.seminorm v).comp _, fun _ => hg.upper _, fun l => ?_⟩
  obtain ⟨E, hE, h⟩ := hg.lower (l.comp r)
  refine ⟨E, hE, fun v x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h v (f x)

theorem submodule (S : Submodule K V) : Good (fun v (x : S) => g v x) :=
  hg.comp S.subtype_injective

variable [Laws P]

theorem upper_finite [Finite ι] (x : ι → V) :
    ∃ E, Light E ∧ ∀ v i, g v (x i) ≤ exp (E v) := by
  choose E hE h using fun i => hg.upper (x i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v i => (h i v).trans (exp_le_exp.mpr <| h' v i)⟩

theorem lower_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x i, abv v (f i x) ≤ exp (E v) * g v x := by
  choose E hE h using fun i => hg.lower (f i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v x i => (h i v x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| h' v i) (hg.nonneg ..))⟩

theorem light_log (x : V) : Light fun v => log (g v x) := by
  by_cases hx : x = 0
  · simpa only [hx, hg.map_zero, log_zero] using (light_zero (P := P))
  obtain ⟨A, hA, ha⟩ := hg.upper x
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨B, hB, hb⟩ := hg.lower f
  refine light_squeeze hB.neg hA (fun v => ?_) (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (ha v))
  rw [← exp_le_exp, exp_log (hg.pos v hx), exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _), mul_comm]
  simpa [hf] using hb v x

theorem hasMean_height (x : V) : HasMean (fun v => log (g v x)) (height g x) :=
  (hg.light_log _).hasMean

theorem height_zero : height g 0 = 0 := by simp [height, hg.map_zero, mean_zero]

theorem height_smul {a : K} (ha : a ≠ 0) (x : V) :
    height g (a • x) = height g x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  have e v : log (g v (a • x)) = log (abv v a) + log (g v x) := by
    rw [hg.smul, log_mul (by simpa) (hg.pos v hx).ne']
  unfold height
  simp_rw [e]
  exact (((hasMean_log _).add (hg.hasMean_height _)).eq).trans (zero_add _)

theorem height_le {x : V} (hx : x ≠ 0)
    {E : P → ℝ} (hE : Light E) (h : ∀ v, g v x ≤ exp (E v)) :
    height g x ≤ mean E :=
  (hg.hasMean_height x).le hE.hasMean (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (h v))

end Good

/-! ## Sup and test gauges -/

theorem isGauge_abv (v : P) : IsGauge v (abv v) where
  toIsSeminorm := isSeminorm_abv v
  bound f := by
    refine ⟨abv v (f 1), fun x => ?_⟩
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

theorem good_abv [Laws P] : Good (fun v : P => abv v) where
  seminorm := isSeminorm_abv
  upper x := ⟨_, light_log x, fun _ => le_exp_log _⟩
  lower f := by
    refine ⟨_, light_log (f 1), fun v x => ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_exp_log _) ((abv v).nonneg _))
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

omit [AddCommGroup V] [Module K V] in
theorem copies_le {g : V → ℝ} {x : ι → V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, g (x i) ≤ c) : copies g x ≤ c := Real.iSup_le h hc

omit [AddCommGroup V] [Module K V] in
theorem le_copies [Finite ι] (g : V → ℝ) (x : ι → V) (i : ι) :
    g (x i) ≤ copies g x := le_ciSup (Set.finite_range (fun i => g (x i))).bddAbove i

theorem IsSeminorm.copies [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g) :
    IsSeminorm v (copies (ι := ι) g) :=
  isSeminorm_iSup (fun i => hg.comp (LinearMap.proj (φ := fun _ => V) i))
    (fun _ => (Set.finite_range _).bddAbove)

theorem IsSeminorm.copies_single [Finite ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) (i : ι) (x : V) : Gauge.copies g (Pi.single i x) = g x := by
  apply le_antisymm
  · refine copies_le (hg.nonneg _) fun j => ?_
    by_cases h : j = i
    · rw [h, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, hg.map_zero]; exact hg.nonneg _
  · simpa using le_copies g (Pi.single i x) i

theorem IsSeminorm.bound_on_copies [Fintype ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) {h : W → ℝ} (hh : IsSeminorm v h)
    (f : (ι → V) →ₗ[K] W) {c : ℝ}
    (hf : ∀ y i, h (f (Pi.single i y)) ≤ exp c * g y) (x) :
    h (f x) ≤ exp (arch v (log (Fintype.card ι)) + c) * Gauge.copies g x := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  rw [exp_add, mul_assoc]
  exact hh.sum_bound' (mul_nonneg (exp_pos _).le (hg.copies.nonneg _))
    (fun i => (hf _ i).trans <| mul_le_mul_of_nonneg_left (le_copies g x i) (exp_pos _).le)

theorem IsGauge.copies [Finite ι] {g : V → ℝ} (hg : IsGauge v g) :
    IsGauge v (copies (ι := ι) g) := by
  refine ⟨hg.toIsSeminorm.copies, fun f => ?_⟩
  cases nonempty_fintype ι
  obtain ⟨c, hc⟩ := hg.bound_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
  exact ⟨_, hg.bound_on_copies (isSeminorm_abv _) f (c := c) hc⟩

theorem Good.copies [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) :
    Good (fun v => copies (ι := ι) (g v)) := by
  refine ⟨fun v => (hg.seminorm v).copies, fun x => ?_, fun f => ?_⟩
  · obtain ⟨E, hE, h⟩ := hg.upper_finite x
    exact ⟨E, hE, fun v => copies_le (exp_pos _).le (h v)⟩
  · cases nonempty_fintype ι
    obtain ⟨E, hE, h⟩ := hg.lower_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
    exact ⟨_, (light_arch _).add hE,
      fun v => (hg.seminorm v).bound_on_copies (isSeminorm_abv _) f (c := E v) (h v)⟩

theorem sup_nonneg (v : P) (x : ι → K) : 0 ≤ sup v x :=
  iSup_nonneg (fun _ => (abv v).nonneg _)

theorem sup_le {x : ι → K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, abv v (x i) ≤ c) :
    sup v x ≤ c := Real.iSup_le h hc

theorem le_sup [Finite ι] (v : P) (x : ι → K) (i : ι) :
    abv v (x i) ≤ sup v x := le_copies _ _ _

theorem isGauge_sup [Finite ι] (v : P) : IsGauge v (sup (ι := ι) v) :=
  (isGauge_abv v).copies

theorem good_sup [Laws P] [Finite ι] : Good (sup (P := P) (ι := ι)) :=
  good_abv.copies

@[simp]
theorem sup_single [Finite ι] [DecidableEq ι] (v : P) (i : ι) (x : K) :
    sup v (Pi.single i x) = abv v x :=
  (isSeminorm_abv v).copies_single i x

/-! ## Estimates via a basis -/

theorem good_repr [Laws P] [Finite ι] (b : Basis ι K V) :
    Good (fun v : P => fun x => sup v (b.repr x)) := by
  simpa only [LinearEquiv.coe_coe, Basis.equivFun_apply] using
    (good_sup (P := P)).comp (f := b.equivFun.toLinearMap) b.equivFun.injective

@[simp]
theorem sup_repr_self [Finite ι] (v : P) (b : Basis ι K V) (i) :
    sup v (b.repr (b i)) = 1 := by simp [Finsupp.single_eq_pi_single]

theorem IsSeminorm.le_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {x : V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, abv v (b.repr x i) * g (b i) ≤ C) :
    g x ≤ exp (arch v (log (finrank K V))) * C := by
  cases nonempty_fintype ι
  rw [← b.sum_repr x, Module.finrank_eq_card_basis b]
  exact hg.sum_bound' hC (fun i => by rw [hg.smul]; exact h i)

theorem IsSeminorm.le_repr [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {c : ℝ} (h : ∀ i, g (b i) ≤ exp c) (x : V) :
    g x ≤ exp (arch v (log (finrank K V)) + c) * sup v (b.repr x) := by
  rw [exp_add, mul_assoc, mul_comm (exp c)]
  exact hg.le_of_basis b (mul_nonneg (sup_nonneg ..) (exp_pos _).le)
    (fun i => mul_le_mul (le_sup v _ i) (h i) (hg.nonneg _) (sup_nonneg ..))

theorem exists_exp_upper [Finite ι] (x : ι → ℝ) :
    ∃ c : ℝ, ∀ i, x i ≤ exp c := by
  obtain ⟨C, hC⟩ := (Set.finite_range x).bddAbove
  exact ⟨_, fun i => (hC (Set.mem_range_self i)).trans (le_exp_log _)⟩

theorem IsGauge.lower_basis [Finite ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    ∃ c : ℝ, ∀ x i, abv v (b.repr x i) ≤ exp c * g x :=
  hg.bound_finite b.coord

theorem Good.lower_basis [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) (b : Basis ι K V) :
    ∃ E, Light E ∧ ∀ v x i, abv v (b.repr x i) ≤ exp (E v) * g v x :=
  hg.lower_finite b.coord

theorem IsSeminorm.compare_basis [Finite ι]
    {g h : V → ℝ} (hg : IsSeminorm v g) (hh : IsSeminorm v h)
    (b : Basis ι K V) {c d : ℝ} (hc : ∀ i, g (b i) ≤ exp c)
    (hd : ∀ x i, abv v (b.repr x i) ≤ exp d * h x) (x) :
    g x ≤ exp (arch v (log (finrank K V)) + c + d) * h x := by
  refine (hg.le_repr b hc x).trans ?_
  rw [exp_add _ d, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sup_le (mul_nonneg (exp_pos _).le (hh.nonneg _)) (hd x)) (exp_pos _).le

theorem Good.bound_map [Laws P] [FiniteDimensional K V]
    {g : P → V → ℝ} {h : P → W → ℝ} (hg : Good g) (hh : Good h) (f : V →ₗ[K] W) :
    ∃ E, Light E ∧ ∀ v x, h v (f x) ≤ exp (E v) * g v x := by
  let b := Module.finBasis K V
  obtain ⟨E, hE, he⟩ := hh.upper_finite (fun i => f (b i))
  obtain ⟨F, hF, hf⟩ := hg.lower_basis b
  exact ⟨_, ((light_arch _).add hE).add hF,
    fun v => ((hh.seminorm v).comp f).compare_basis (hg.seminorm v) b (he v) (hf v)⟩

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Det
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local and global determinant cost

* tests (bounds for the determinant of linear forms),
* change of basis and reindexing,
* height bounds and monotonicity,
* pivoting; existence of near-Auerbach bases.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι κ : Type*} {v : P}

/-! ## Evaluation matrices and determinant bounds -/

theorem evalMatrix_coord (b : Basis ι K V) (x : κ → V) :
    evalMatrix b.coord x = b.toMatrix x := rfl

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem evalMatrix_coord_self (b : Basis ι K V) :
    evalMatrix b.coord b = 1 := by simp [evalMatrix_coord]

section

variable {L : Type*} [Field L] [Algebra K L]

omit [DecidableEq ι] in
theorem evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : κ → V) :
    evalMatrix f b * (b.toMatrix x).map (algebraMap K L) = evalMatrix f x := by
  ext i j
  simp only [Matrix.mul_apply, evalMatrix_apply, Matrix.map_apply, Basis.toMatrix_apply]
  simp_rw [mul_comm (f i _), ← Algebra.smul_def, ← map_smul, ← map_sum, Basis.sum_repr]

theorem det_evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : ι → V) :
    (evalMatrix f b).det * algebraMap K L (b.det x) = (evalMatrix f x).det := by
  rw [← evalMatrix_mul b f x, Matrix.det_mul, Basis.det_apply, RingHom.map_det]
  rfl

private theorem log_factorial_le (n : ℕ) : log n.factorial ≤ n * log n := by
  rw [log_le_iff_le_exp (by exact_mod_cast n.factorial_pos), exp_nat_mul]
  exact le_trans (by exact_mod_cast n.factorial_le_pow : (n.factorial : ℝ) ≤ (n : ℝ) ^ n)
    (pow_le_pow_left₀ (by positivity) (le_exp_log _) _)

variable {α : AbsoluteValue L ℝ}

theorem abv_algebraMap (hα : IsSeminorm v α) (x : K) : α (algebraMap K L x) = abv v x := by
  simpa [Algebra.smul_def] using hα.smul x 1

theorem abv_det_le (hα : IsSeminorm v α) (M : Matrix ι ι L) (r c : ι → ℝ)
    (h : ∀ i j, α (M i j) ≤ exp (r i + c j)) :
    α M.det ≤ exp ((∑ i, r i) + (∑ j, c j) +
      Fintype.card ι * arch v (log (Fintype.card ι))) := by
  rw [Matrix.det_apply]
  refine (hα.sum_bound' (C := exp ((∑ i, r i) + (∑ j, c j)))
    (exp_pos _).le (fun σ => ?_)).trans ?_
  · rw [α.map_units_int_smul, map_prod]
    refine (Finset.prod_le_prod (fun _ _ => α.nonneg _) (fun i _ => h (σ i) i)).trans ?_
    rw [← exp_sum, Finset.sum_add_distrib, Equiv.sum_comp σ]
  · rw [← exp_add, exp_le_exp, Fintype.card_perm, add_comm, ← arch_const_mul]
    exact add_le_add le_rfl (arch_mono _ (log_factorial_le _))

end

/-! ## Local lower bound -/

theorem le_logDet {g : V → ℝ} {b : Basis ι K V} {c : ℝ}
    (h : ∀ a, c ≤ frameCost v g b a) : c ≤ logDet v g b :=
  have : Nonempty (Basis ι K V) := ⟨b⟩
  le_ciInf h

theorem det_pos (v : P) (b a : Basis ι K V) : 0 < abv v (b.det a) :=
  (abv v).pos (b.isUnit_det a).ne_zero

section

variable {L : Type*} [Field L] [Algebra K L] {α : AbsoluteValue L ℝ} {g : V → ℝ}

theorem tests_le_frameCost (hα : IsSeminorm v α)
    (f : ι → V →ₗ[K] L) (w : ι → ℝ)
    (hf : ∀ x i, α (f i x) ≤ exp (-w i) * g x)
    (b : Basis ι K V) (hd : (evalMatrix f b).det ≠ 0) (a : Basis ι K V) :
    log (α (evalMatrix f b).det) + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  have h (i j) : α (evalMatrix f a i j) ≤ exp (-w i + log (g (a j))) := by
    rw [exp_add]
    exact (hf _ i).trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
  have H := abv_det_le hα (evalMatrix f a) (fun i => -w i) (fun j => log (g (a j))) h
  have hp := α.pos hd
  have hp' := det_pos v b a
  rw [Finset.sum_neg_distrib, ← Module.finrank_eq_card_basis b,
    ← det_evalMatrix_mul b f a, map_mul, abv_algebraMap hα,
    ← log_le_iff_le_exp (mul_pos hp hp'), log_mul hp.ne' hp'.ne'] at H
  unfold frameCost
  linear_combination H

theorem tests_le_logDet (hα : IsSeminorm v α)
    (f : ι → V →ₗ[K] L) (w : ι → ℝ)
    (hf : ∀ x i, α (f i x) ≤ exp (-w i) * g x)
    (b : Basis ι K V) (hd : (evalMatrix f b).det ≠ 0) :
    log (α (evalMatrix f b).det) + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  le_logDet (tests_le_frameCost hα f w hf b hd)

end

section

variable {g : V → ℝ}

theorem le_frameCost_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) (a) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  simpa [evalMatrix_coord_self] using tests_le_frameCost
    (g := g) (isSeminorm_abv v) b.coord w h b (by simp [evalMatrix_coord_self]) a

theorem le_logDet_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  le_logDet (le_frameCost_of_repr b w h)

theorem le_logDet_of_repr_const (b : Basis ι K V) (c : ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp c * g x) :
    - (finrank K V * (c + arch v (log (finrank K V)))) ≤ logDet v g b := by
  have H := le_logDet_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  rw [Finset.sum_const, Finset.card_univ, ← Module.finrank_eq_card_basis b, nsmul_eq_mul] at H
  linear_combination H

namespace IsGauge

variable (hg : IsGauge v g)
include hg

theorem bddBelow (b : Basis ι K V) : BddBelow (Set.range (frameCost v g b)) := by
  obtain ⟨c, hc⟩ := hg.lower_basis b
  have h := le_frameCost_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  exact ⟨_, Set.forall_mem_range.mpr h⟩

theorem logDet_le_frameCost (b a : Basis ι K V) :
    logDet v g b ≤ frameCost v g b a :=
  ciInf_le (hg.bddBelow b) a

theorem logDet_le_sum (b : Basis ι K V) : logDet v g b ≤ ∑ i, log (g (b i)) := by
  rw [← frameCost_self v]
  exact hg.logDet_le_frameCost ..

theorem logDet_le_of_basis (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ i, g (b i) ≤ exp (w i)) : logDet v g b ≤ ∑ i, w i :=
  (hg.logDet_le_sum b).trans <| Finset.sum_le_sum
    fun i _ => (log_le_iff_le_exp (hg.pos (b.ne_zero i))).mpr (h _)

theorem logDet_le_zero (b : Basis ι K V) (h : ∀ i, g (b i) ≤ 1) : logDet v g b ≤ 0 := by
  simpa using hg.logDet_le_of_basis b (fun _ => 0) (by simpa)

end IsGauge

end

/-! ## Change of basis -/

section

variable (v : P) (g : V → ℝ) (h : W → ℝ)

theorem frameCost_change (b b' a : Basis ι K V) :
    frameCost v g b' a = frameCost v g b a + log (abv v (b.det b')) := by
  unfold frameCost
  rw [← Basis.det_mul_det b b' a, map_mul,
    log_mul (det_pos ..).ne' (det_pos ..).ne']
  ring

variable [Fintype κ] [DecidableEq κ]

theorem frameCost_reindex (e : ι ≃ κ) (b a : Basis ι K V) :
    frameCost v g (b.reindex e) (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.det_reindex, show a.reindex e ∘ e = ⇑a from funext (by simp)]
  rw [← Equiv.sum_comp e]
  simp

theorem logDet_reindex (e : ι ≃ κ) (b : Basis ι K V) :
    logDet v g (b.reindex e) = logDet v g b := by
  have hs : Function.Surjective (fun a : Basis ι K V => a.reindex e) :=
    fun a => ⟨a.reindex e.symm, by ext; simp⟩
  unfold logDet
  rw [← hs.iInf_comp]
  exact iInf_congr (frameCost_reindex v g e b)

end

theorem IsGauge.logDet_change {g : V → ℝ} (hg : IsGauge v g) (b b' : Basis ι K V) :
    logDet v g b' = logDet v g b + log (abv v (b.det b')) := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    exact le_logDet (fun a => sub_le_iff_le_add.mpr
      ((hg.logDet_le_frameCost b' a).trans_eq (frameCost_change v g b b' a)))
  exact le_logDet (fun a => (add_le_add_left (hg.logDet_le_frameCost b a) _).trans_eq
    (frameCost_change v g b b' a).symm)

/-! ## Monotonicity -/

section

variable {g h : V → ℝ}

lemma log_le_of_le_exp_mul {x y c : ℝ} (hx : 0 < x) (h : x ≤ exp c * y) :
    log x ≤ log y + c := by
  rw [log_le_iff_le_exp hx, add_comm, exp_add]
  exact h.trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)

namespace IsGauge

variable (hg : IsGauge v g)
include hg

theorem logDet_le_add (c : ℝ) (hle : ∀ x, g x ≤ exp c * h x) (b : Basis ι K V) :
    logDet v g b ≤ logDet v h b + finrank K V * c := by
  rw [← sub_le_iff_le_add]
  refine le_logDet fun a => sub_le_iff_le_add.mpr ((hg.logDet_le_frameCost b a).trans ?_)
  have hf := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    log_le_of_le_exp_mul (hg.pos (a.ne_zero i)) (hle _))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hf
  unfold frameCost
  rw [Module.finrank_eq_card_basis a]
  linear_combination hf

theorem logDet_scale (c : ℝ) (b : Basis ι K V) :
    logDet v (fun x => exp c * g x) b = logDet v g b + finrank K V * c := by
  apply le_antisymm
  · exact (hg.scale (exp_pos _)).logDet_le_add c (fun _ => le_rfl) b
  · rw [← le_sub_iff_add_le, sub_eq_add_neg, ← mul_neg]
    exact hg.logDet_le_add _ (fun _ => by rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]) b

end IsGauge

end

/-! ## Global cost -/

namespace Good

variable [Laws P] {g h : P → V → ℝ} (hg : Good g)
include hg

theorem light_logDet (b : Basis ι K V) : Light fun v => logDet v (g v) b := by
  obtain ⟨E, hE, he⟩ := hg.lower_basis b
  refine light_squeeze ((hE.add (light_arch _)).const_mul _).neg
    (light_sum (s := Finset.univ) (fun i _ => hg.light_log (b i)))
    (fun v => le_logDet_of_repr_const b (E v) (he v)) ?_
  exact fun v => (hg.isGauge v).logDet_le_sum b

theorem cost_eq (b : Basis ι K V) : cost g = mean (fun v => logDet v (g v) b) := by
  have : FiniteDimensional K V := b.equivFun.symm.finiteDimensional
  rw [cost, dite_eq_left this]
  let a := Module.finBasis K V
  let b' := b.reindex (b.indexEquiv a)
  have e v : logDet v (g v) b = logDet v (g v) a + log (abv v (a.det b')) :=
    (logDet_reindex ..).symm.trans ((hg.isGauge v).logDet_change a b')
  simp_rw [e]
  rw [mean_add (hg.light_logDet a) (Laws.light_log _), product_formula, add_zero]

theorem hasMean_logDet (b : Basis ι K V) :
    HasMean (fun v => logDet v (g v) b) (cost g) :=
  ⟨hg.light_logDet b, (hg.cost_eq b).symm⟩

omit [DecidableEq ι] in
theorem cost_le_sum_height (b : Basis ι K V) : cost g ≤ ∑ i, height g (b i) :=
  (hg.hasMean_logDet b).le (hasMean_sum (fun i _ => hg.hasMean_height (b i)))
    (fun v => (hg.isGauge v).logDet_le_sum b)

end Good

/-! ## Zero and rank one -/

theorem logDet_subsingleton [Subsingleton V] (v : P) (g : V → ℝ) (b : Basis ι K V) :
    logDet v g b = 0 := by
  have : IsEmpty ι := ⟨fun i => b.ne_zero i (Subsingleton.elim ..)⟩
  have : Nonempty (Basis ι K V) := ⟨b⟩
  simp [logDet, frameCost]

theorem cost_subsingleton [Laws P] [Subsingleton V] (g : P → V → ℝ) : cost g = 0 := by
  simp [cost, logDet_subsingleton, mean_zero]

theorem IsGauge.logDet_line [Unique ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    logDet v g b = log (g (b default)) := by
  have : Nonempty (Basis ι K V) := ⟨b⟩
  refine (iInf_congr (fun a => ?_)).trans ciInf_const
  have he := b.sum_repr (a default)
  have he' : (b.det a) • b default = a default := by
    rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    rwa [Fintype.sum_unique] at he
  unfold frameCost
  rw [Fintype.sum_unique, ← he', hg.smul, log_mul (det_pos ..).ne' (hg.pos (b.ne_zero _)).ne']
  ring

theorem Good.cost_line [Laws P] {g : P → V → ℝ} (hg : Good g) (hr : finrank K V = 1)
    {x : V} (hx : x ≠ 0) : cost g = height g x := by
  have : FiniteDimensional K V := .of_finrank_pos (by rw [hr]; decide)
  let b := Module.finBasisOfFinrankEq K V hr
  have h := b.sum_repr x
  rw [Fintype.sum_unique] at h
  have hne : b.repr x default ≠ 0 := by
    intro hn
    rw [hn, zero_smul] at h
    exact hx h.symm
  conv_rhs => rw [← h]
  rw [hg.height_smul hne, hg.cost_eq b]
  simp_rw [fun v => (hg.isGauge v).logDet_line b]
  rfl

/-! ## The standard sup gauge -/

theorem logDet_sup_le_zero (v : P) :
    logDet v (sup v) (Pi.basisFun K ι) ≤ 0 :=
  (isGauge_sup v).logDet_le_zero _ (fun _ => by simp)

theorem le_logDet_sup (v : P) :
    - (Fintype.card ι * arch v (log (Fintype.card ι))) ≤
      logDet v (sup v) (Pi.basisFun K ι) := by
  have h (x : ι → K) (i) :
      abv v ((Pi.basisFun K ι).repr x i) ≤ exp 0 * sup v x := by
    rw [Pi.basisFun_repr, exp_zero, one_mul]
    exact le_sup ..
  simpa only [Module.finrank_pi, zero_add] using le_logDet_of_repr_const _ 0 h

/-! ## Pivoting -/

open Function (update)

theorem det_update (a : Basis ι K V) (i) (x) :
    a.det (update (⇑a) i x) = a.repr x i := by
  rw [Basis.det_apply, Basis.toMatrix_update, ← Matrix.cramer_apply]
  simp [Matrix.cramer_one]

theorem exists_basis_det (b : Basis ι K V) {x : ι → V} (h : b.det x ≠ 0) :
    ∃ a : Basis ι K V, ⇑a = x :=
  let h' := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)
  ⟨_, Basis.coe_mk h'.1 h'.2.ge⟩

theorem frameCost_perm (v : P) (g : V → ℝ) (b a : Basis ι K V) (e : ι ≃ ι) :
    frameCost v g b (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.coe_reindex, AlternatingMap.map_perm _ _ e.symm,
    AbsoluteValue.map_units_int_smul]
  exact congrArg (· - _) (e.symm.sum_comp (fun i => log (g (a i))))

theorem frame_update (v : P) (g : V → ℝ) (b a : Basis ι K V)
    {i} {x} (h : a.repr x i ≠ 0) :
    ∃ a' : Basis ι K V, ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' = frameCost v g b a +
        (log (g x) - (log (abv v (a.repr x i)) + log (g (a i)))) := by
  obtain ⟨a', he⟩ := exists_basis_det (x := update (⇑a) i x) a (by rwa [det_update])
  refine ⟨a', he, ?_⟩
  rw [frameCost_change v g a b a', frameCost_change v g a b a,
    frameCost_self, frameCost, he, det_update]
  have e :
      (∑ j, log (g (update (⇑a) i x j))) - (∑ j, log (g (a j))) =
        log (g x) - log (g (a i)) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i, Function.update_self]
    intro j hj
    rw [Function.update_of_ne hj, sub_self]
  linear_combination e

namespace IsGauge

variable {g : V → ℝ} (hg : IsGauge v g)
include hg

/-- Pivoting with controlled cost. -/
theorem exists_exchange (b a : Basis ι K V) {x : V} (hx : x ≠ 0) :
    ∃ i, a.repr x i ≠ 0 ∧ ∃ a' : Basis ι K V,
      ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' ≤ frameCost v g b a + arch v (log (finrank K V)) := by
  have : Nonempty ι := by
    by_contra! h
    exact hx (by simpa using (a.sum_repr x).symm)
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => abv v (a.repr x i) * g (a i))
  have h := hg.le_of_basis a (mul_nonneg ((abv v).nonneg _) (hg.nonneg _)) hi
  have hd : a.repr x i ≠ 0 := by
    intro he
    rw [he, map_zero, zero_mul, mul_zero] at h
    exact (hg.pos hx).not_ge h
  obtain ⟨a', he, e⟩ := frame_update v g b a hd
  refine ⟨i, hd, a', he, ?_⟩
  have hl := log_le_of_le_exp_mul (hg.pos hx) h
  rw [log_mul ((abv v).pos hd).ne' (hg.pos (a.ne_zero _)).ne'] at hl
  rw [e]
  linear_combination hl

end IsGauge

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_NFLaws
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fin_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.inf_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qFinPlace_resPrime _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauges and determinants over number fields: basics

* Height comparisons (also general systems).
* `Laws` for `Place K`.
* Gauges good off a finite set.
* Computing determinant norms via tests in the completion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem Good.height_scale [Laws P] {g : P → V → ℝ} (hg : Good g)
    {E : P → ℝ} (hE : Light E) {x : V} (hx : x ≠ 0) :
    height (fun v x => exp (E v) * g v x) x = height g x + mean E := by
  have h v : log (exp (E v) * g v x) = log (g v x) + E v := by
    rw [log_mul (exp_pos _).ne' (hg.pos v hx).ne', log_exp, add_comm]
  unfold height
  simp_rw [h]
  exact mean_add (hg.light_log x) hE

theorem Good.height_le_add [Laws P] {g : P → V → ℝ} {h : P → W → ℝ}
    (hg : Good g) (hh : Good h)
    {E : P → ℝ} (hE : Light E) {x : V} (hx : x ≠ 0) {y : W}
    (hle : ∀ v, g v x ≤ exp (E v) * h v y) :
    height g x ≤ height h y + mean E :=
  (hg.hasMean_height x).le ((hh.hasMean_height y).add hE.hasMean)
    (fun v => log_le_of_le_exp_mul (hg.pos v hx) (hle v))

/-! ## The mean -/

open Filter

variable [NumberField K]

theorem light_iff_eventually {f : Place K → ℝ} :
    Light f ↔ ∀ᶠ v in cofinite, f v = 0 := Iff.rfl

theorem Light.hasFiniteSupport {f : Place K → ℝ} (hf : Light f) :
    Function.HasFiniteSupport f := hf

theorem Light.hasSum {f : Place K → ℝ} (hf : Light f) :
    HasSum (fun v => v.weight * f v) (mean f) :=
  hasSum_finsum (hf.hasFiniteSupport.mul_right _)

instance instLawsPlace : Laws (Place K) where
  light_arch c := Place.finite_isInf.subset fun v hv =>
    of_not_not fun h => hv (arch_eq_zero h c)
  light_log x := Place.hasFiniteSupport_log x
  light_of_le {f g} hg h := light_iff_eventually.mpr
    ((light_iff_eventually.mp hg).mono fun v hv =>
      abs_nonpos_iff.mp ((h v).trans_eq (by rw [hv, abs_zero])))
  light_add hf hg := hf.hasFiniteSupport.add hg.hasFiniteSupport
  light_mul c {_} hf := hf.hasFiniteSupport.mul_right (fun _ => c)
  mean_arch c := by
    rw [mean_place]
    refine Eq.trans ?_ ((congrArg (· * c) (Place.sum_weight_base K none)).trans (one_mul _))
    rw [finsum_mul]
    apply finsum_congr
    intro v
    by_cases h : v.base = none
    · rw [ite_eq_left h, arch_eq h]
    · rw [ite_eq_right h, arch_eq_zero h, mul_zero, zero_mul]
  product_formula := Place.product_formula
  mean_mono hf hg h := hasSum_le
    (fun v => mul_le_mul_of_nonneg_left (h v) v.weight_pos.le) hf.hasSum hg.hasSum
  mean_add hf hg := by
    simp only [mean_place, mul_add]
    exact finsum_add_distrib (hf.hasFiniteSupport.mul_right _) (hg.hasFiniteSupport.mul_right _)
  mean_mul c {_} _ := by
    rw [mean_place, mean_place, mul_finsum]
    exact finsum_congr fun _ => mul_left_comm ..

theorem Light.eventually {f : Place K → ℝ} (hf : Light f) :
    ∀ᶠ v in cofinite, f v = 0 := hf

theorem exists_light_of_eventually {R : Place K → ℝ → Prop}
    (h : ∀ v, ∃ c, R v c) (he : ∀ᶠ v in cofinite, R v 0) :
    ∃ E, Light E ∧ ∀ v, R v (E v) := by
  choose c hc using h
  exact ⟨fun v => if R v 0 then 0 else c v, light_iff_eventually.mpr
    (he.mono fun v hv => ite_eq_left hv), fun v => by beta_reduce; split <;> [assumption; exact hc v]⟩

/-! ## The `Good` predicate via agreement at almost all places -/

theorem good_of_eventuallyEq {g h : Place K → V → ℝ}
    (hg : ∀ v, IsGauge v (g v)) (hh : Good h) (he : g =ᶠ[cofinite] h) : Good g where
  seminorm v := (hg v).toIsSeminorm
  upper x := by
    apply exists_light_of_eventually (R := fun v c => g v x ≤ exp c)
      (fun _ => ⟨_, le_exp_log _⟩)
    obtain ⟨E, hE, hbound⟩ := hh.upper x
    filter_upwards [he, hE.eventually] with v he' hE'
    rw [he', ← hE']
    exact hbound _
  lower f := by
    apply exists_light_of_eventually (R := fun v c => ∀ x, abv v (f x) ≤ exp c * g v x)
      (fun v => (hg v).bound_exp _)
    obtain ⟨E, hE, hbound⟩ := hh.lower f
    filter_upwards [he, hE.eventually] with v he' hE'
    rw [he', ← hE']
    exact hbound _

theorem Good.eventuallyEq [FiniteDimensional K V] {g h : Place K → V → ℝ}
    (hg : Good g) (hh : Good h) : g =ᶠ[cofinite] h := by
  obtain ⟨E, hE, he⟩ := hg.bound_map hh LinearMap.id
  obtain ⟨F, hF, hf⟩ := hh.bound_map hg LinearMap.id
  filter_upwards [hE.eventually, hF.eventually] with v he' hf'
  funext x
  exact le_antisymm (by simpa [hf'] using hf v x) (by simpa [he'] using he v x)

/-! ## Tests in the completion -/

variable {ι : Type*} {v : Place K}

theorem isSeminorm_completion (v : Place K) : IsSeminorm v (fun x : v.Completion => ‖x‖) where
  nonneg := norm_nonneg
  add_le := norm_add_le
  smul a x := by rw [Algebra.smul_def, norm_mul, Place.norm_algebraMap, abv_place]
  nonarch hv := by
    have := v.isUltrametricDist hv
    exact IsUltrametricDist.isNonarchimedean_norm

variable [Fintype ι] [DecidableEq ι]
variable {g : V → ℝ}

theorem denseRange_evalMatrix (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) :
    DenseRange (evalMatrix (κ := ι) f) := by
  have h₁ : Function.Surjective (evalMatrix f b * ·) :=
    fun M => ⟨_, Matrix.mul_nonsing_inv_cancel_left _ M (isUnit_iff_ne_zero.mpr hd)⟩
  have h₂ : DenseRange (fun M : Matrix ι ι K => M.map (algebraMap K v.Completion)) := by
    exact DenseRange.piMap (fun _ => DenseRange.piMap (fun _ => v.denseRange_algebraMap))
  have h := h₁.denseRange.comp h₂ (continuous_const.mul continuous_id)
  apply Dense.mono ?_ h
  rintro _ ⟨M, rfl⟩
  obtain ⟨x, rfl⟩ := b.toMatrixEquiv.surjective M
  exact ⟨x, (evalMatrix_mul b f x).symm⟩

/-- A rational basis with evaluations close to standard, in a convenient form. -/
theorem exists_basis_evalMatrix (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Basis ι K V, exp (-ε) < ‖(evalMatrix f a).det‖ ∧
      ∀ i j, ‖f i (a j)‖ ≤ exp (-w i) * exp (w j + ε) := by
  let U : Set (Matrix ι ι v.Completion) :=
    {M | exp (-ε) < ‖M.det‖ ∧ ∀ i j, ‖M i j‖ < exp (-w i) * exp (w j + ε)}
  have hop : IsOpen U := by
    simp only [U, Set.ofPred_and, Set.ofPred_forall]
    refine (isOpen_lt continuous_const continuous_id.matrix_det.norm).inter ?_
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_id.matrix_elem i j).norm continuous_const
  have hm : (1 : Matrix ι ι v.Completion) ∈ U := by
    refine ⟨by simpa, fun i j => ?_⟩
    by_cases hij : i = j
    · subst j
      rw [Matrix.one_apply_eq, norm_one, ← exp_add, neg_add_cancel_left, one_lt_exp_iff]
      exact hε
    · rw [Matrix.one_apply_ne hij, norm_zero]
      positivity
  obtain ⟨x, hxdet, hx⟩ := (denseRange_evalMatrix b f hd).exists_mem_open hop ⟨1, hm⟩
  have hb : b.det x ≠ 0 := by
    intro h
    rw [← det_evalMatrix_mul b, h, map_zero, mul_zero, norm_zero] at hxdet
    exact (exp_pos _).not_gt hxdet
  obtain ⟨a, rfl⟩ := exists_basis_det b hb
  exact ⟨a, hxdet, fun i j => (hx i j).le⟩

theorem le_logDet_weighted
    (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ)
    (h : ∀ x i, ‖f i x‖ ≤ exp (-w i) * g x) :
    log ‖(evalMatrix f b).det‖ + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  tests_le_logDet (α := NormedField.toAbsoluteValue _)
    (isSeminorm_completion v) f w h b hd

theorem IsGauge.logDet_le_weighted (hg : IsGauge v g)
    (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ)
    (h : ∀ x (t : ℝ), 0 < t → (∀ i, ‖f i x‖ ≤ exp (-w i) * t) → g x ≤ t) :
    logDet v g b ≤ log ‖(evalMatrix f b).det‖ + (∑ i, w i) := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  let δ := ε / (1 + Fintype.card ι)
  have hδ : 0 < δ := by unfold δ; positivity
  have eδ : δ * (1 + Fintype.card ι) = ε := div_mul_cancel₀ ε (by positivity)
  obtain ⟨a, ha, hf⟩ := exists_basis_evalMatrix b f hd w hδ
  have hdet := (le_log_iff_exp_le ((exp_pos _).trans ha)).mpr ha.le
  rw [← det_evalMatrix_mul b f a, norm_mul, Place.norm_algebraMap, ← abv_place,
    log_mul (norm_ne_zero_iff.mpr hd) (det_pos ..).ne'] at hdet
  have hu := hg.logDet_le_of_basis a (fun i => w i + δ)
    (fun i => h _ _ (exp_pos _) (fun j => hf j i))
  rw [hg.logDet_change b a, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hu
  linear_combination hu + hdet + eδ

/-- Lower estimate and upper estimate (with a common log error `c` on the upper side). -/
theorem IsGauge.logDet_weighted (hg : IsGauge v g)
    (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ) (c : ℝ)
    (hl : ∀ x i, ‖f i x‖ ≤ exp (-w i) * g x)
    (hu : ∀ x (t : ℝ), 0 < t → (∀ i, ‖f i x‖ ≤ exp (-w i) * t) → g x ≤ exp c * t) :
    logDet v g b - (log ‖(evalMatrix f b).det‖ + (∑ i, w i)) ∈
      Set.Icc (-(finrank K V * arch v (log (finrank K V)))) (finrank K V * c) := by
  constructor
  · linear_combination le_logDet_weighted b f hd w hl
  have h := (hg.scale (exp_pos (-c))).logDet_le_weighted b f hd w (by
    intro x t ht hx
    rw [exp_neg]
    exact (inv_mul_le_iff₀ (exp_pos _)).mpr (hu _ _ ht hx))
  rw [hg.logDet_scale] at h
  linear_combination h

/-! ## Existence of rounding budgets -/

universe u

theorem exists_roundBudget
    (s : Set (Place K)) (hs : s.Finite) :
    ∃ E, Light E ∧ (∀ v, 0 ≤ E v) ∧
      ∀ {X : Type u} (g : Place K → X → ℝ), (∀ v x, 0 ≤ g v x) →
        (∀ v ∉ s, ¬ v.IsInf → ∀ x, ∃ a : K, v.abv a = g v x) → Rounds g E := by
  let step : Place K → ℝ
    | .inf _ => 0
    | .fin w => log w.step
  let E := s.indicator step
  have hE : Light E := hs.subset (Set.support_indicator_subset ..)
  have hEn (v) : 0 ≤ E v := by
    by_cases hv : v ∈ s
    · rw [show E v = step v from Set.indicator_of_mem hv _]
      cases v with
      | inf => exact le_rfl
      | fin w => exact log_nonneg w.one_lt_step.le
    · simp [E, hv]
  refine ⟨E, hE, hEn, fun {_} g h0 hg => ⟨hE, hEn, fun v hv x => ?_⟩⟩
  by_cases hm : v ∈ s
  · rcases (h0 v x).eq_or_lt with e | e
    · exact ⟨0, by simp [← e]⟩
    cases v with
    | inf => exact (hv rfl).elim
    | fin w =>
      rw [show E _ = log w.step from Set.indicator_of_mem hm step, exp_log w.step_pos]
      obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow e w.one_lt_step
      obtain ⟨a, ha⟩ := w.exists_abv_eq_step_zpow (n+1)
      refine ⟨a, ?_⟩
      rw [Place.abv_fin, ha]
      refine ⟨h2.le, ?_⟩
      rw [zpow_add_one₀ w.step_pos.ne', mul_comm]
      exact mul_le_mul_of_nonneg_left h1 w.step_pos.le
  · obtain ⟨a, ha⟩ := hg v hm hv x
    exact ⟨a, by simp [ha, E, hm]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem sup_mem_value [Finite ι] (v : Place K) (x : ι → K) :
    ∃ a : K, v.abv a = sup v x := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0, by simp [sup]⟩
  | inr h =>
    obtain ⟨i, hi⟩ := Finite.exists_max (fun j => v.abv (x j))
    exact ⟨x i, le_antisymm (le_sup v x i) (sup_le (v.abv.nonneg _) hi)⟩

theorem Good.eventually_mem_value [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) :
    ∀ᶠ v in cofinite, ∀ x, ∃ a : K, v.abv a = g v x := by
  filter_upwards [hg.eventuallyEq (good_repr (Module.finBasis K V))] with v hv x
  rw [hv]
  exact sup_mem_value _ _

theorem Good.exists_rounds [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) : ∃ E, Rounds g E := by
  obtain ⟨E, -, -, h⟩ := exists_roundBudget _ (eventually_cofinite.mp hg.eventually_mem_value)
  refine ⟨E, h g hg.nonneg (fun v hv _ => ?_)⟩
  exact of_not_not hv

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Denominator
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.IntermediateField.instIsAlgClosedSubtypeMemAcl _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.finiteIndex_GK _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.affineHeight_zero _root_.OAI.NumberTheory.Transcendence.Arith.projectiveHeight_zero _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fin_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.inf_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing absolute homogeneous coordinates with integral values

In particular this gives small denominators, when they can be taken in the
algebraic closure. Uses the number-field scalar cover lemma, powering first
to absorb the loss.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Gauge Real

section

universe u
variable [ScalarCover.{u}] {ι : Type*}

lemma absolute_scalar {K : Type u} [Field K] [NumberField K]
    {R : Place K → ℝ} (hR : Light R)
    (hr : ∀ w : Place K, ¬w.IsInf → ∃ a, w.abv a = exp (R w))
    (hpos : 0 < mean R)
    {L : Type*} [Field L] [IsAlgClosed L] (i : K →+* L) :
    ∃ d : L, d ≠ 0 ∧ ∀ v : Emb L, v.abv d ≤ exp (R (v.comap i).place) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (fieldLoss K / mean R))
  obtain ⟨hn, hm⟩ := max_lt_iff.mp hn
  have hn' : 0 < n := by exact_mod_cast hn
  obtain ⟨a, ha, h⟩ := ScalarCover.cover (hR.const_mul n)
    (fun w hw ↦ by
      obtain ⟨b, hb⟩ := hr w hw
      exact ⟨b ^ n, by rw [map_pow, hb, exp_nat_mul]⟩)
    (by rw [mean_mul _ hR]; exact (div_le_iff₀ hpos).mp hm.le) _ Function.hasFiniteSupport_zero
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (i a) hn'
  refine ⟨d, ?_, fun v ↦ le_of_pow_le_pow_left₀ hn'.ne' (exp_pos _).le ?_⟩
  · rintro rfl
    rw [zero_pow hn'.ne'] at hd
    exact ((map_ne_zero i).mpr ha) hd.symm
  · rw [← map_pow, hd, ← exp_nat_mul]
    simpa only [Emb.place_abv, sub_zero] using! h (v.comap i).place


variable {L : Type u} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [IsAlgClosed L]

/-- Scale into controlled projective coordinates. -/
lemma exists_absolute_coordinates {x : ι → L} (hx : (Set.range x).Finite)
    {a : ℝ} (ha : projectiveHeight x < a) :
    ∃ d : L, d ≠ 0 ∧ ∀ (v : Emb L) (j : ι), v.abv (d * x j) ≤ exp (v.arch a) := by
  by_cases hx0 : x = 0
  · subst x
    exact ⟨1, one_ne_zero, fun v j ↦ by simpa using (exp_pos (v.arch a)).le⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
  have : Nonempty ι := ⟨j⟩
  let K := jointField x
  let y := jointRep x
  have : NumberField K := numberField_jointField hx
  have hy : (Set.range y).Finite := finiteRange_jointRep hx
  have hy0 : y ≠ 0 := Function.ne_iff.mpr ⟨j, fun h ↦ hj (congrArg Subtype.val h)⟩
  have hm : HasMean (fun w : Place K ↦ log (w.abvMax y)) (projectiveHeight x) := by
    refine ⟨Place.hasFiniteSupport_log_abvMax hy, ?_⟩
    rw [projectiveHeight_joint hx, Place.logHeight_eq _ hy]
    rfl
  have hR := (hasMean_arch a).sub hm

  let i := algebraMap K L
  obtain ⟨d, hd, h⟩ := absolute_scalar hR.light (fun w hw ↦ by
    obtain ⟨j, hj⟩ := w.exists_eq_abvMax hy
    refine ⟨(y j)⁻¹, ?_⟩
    simp [arch, hw, hj, exp_neg, exp_log (w.abvMax_pos hy hy0)])
    (by rw [hR.eq]; exact sub_pos.mpr ha) i
  refine ⟨d, hd, fun v j ↦ ?_⟩
  let w := (v.comap i).place
  have he : arch w a = v.arch a := by simp [w, arch, Place.IsInf, Emb.arch]
  have hu : v.abv (x j) ≤ exp (log (w.abvMax y)) := by
    refine le_trans ?_ ((w.le_abvMax hy j).trans (le_exp_log _))
    unfold w
    rw [Emb.place_abv]
    exact le_rfl
  have hd' : v.abv d ≤ exp (arch w a - log (w.abvMax y)) := h v
  simpa only [sub_add_cancel, he] using v.abv_mul_le hd' hu


lemma exists_absolute_denom {x : ι → L} (hx : (Set.range x).Finite)
    {a : ℝ} (ha : affineHeight x < a) :
    ∃ d : L, d ≠ 0 ∧
      (IsIntegral ℤ d ∧ ∀ σ : L →+* ℂ, ‖σ d‖ ≤ exp a) ∧
      ∀ i, IsIntegral ℤ (d * x i) ∧ ∀ σ : L →+* ℂ, ‖σ (d * x i)‖ ≤ exp a := by
  obtain ⟨d, hd, h⟩ := exists_absolute_coordinates (finiteRange_option hx 1) ha
  have H (y : L) (hy : ∀ v : Emb L, v.abv y ≤ exp (v.arch a)) :
      IsIntegral ℤ y ∧ ∀ σ : L →+* ℂ, ‖σ y‖ ≤ exp a :=
    ⟨(Emb.isIntegral_iff y).mpr fun v hv ↦ by simpa [Emb.arch, hv] using hy v,
      fun σ ↦ hy ⟨none, σ⟩⟩
  exact ⟨d, hd, H _ (fun v ↦ by simpa using h v none), fun i ↦ H _ (fun v ↦ h v (some i))⟩

end

lemma exists_denom_qbar [ScalarCover.{0}] {ι : Type*} [Finite ι] (x : ι → qbar) :
    ∃ d : qbar, d ≠ 0 ∧ IsIntegral ℤ d ∧
      (∀ σ : qbar →+* ℂ, ‖σ d‖ ≤ exp (affineHeight x + 1)) ∧
      (∀ i, IsIntegral ℤ (d * x i)) := by
  obtain ⟨d, hd, ⟨hi, hn⟩, h⟩ := exists_absolute_denom (Set.finite_range x)
    (lt_add_of_pos_right _ zero_lt_one)
  exact ⟨d, hd, hi, hn, fun i ↦ (h i).1⟩

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Operations
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of tuples: operations

Throughout, the ambient field here is an algebraic extension of ℚ; one can e.g.
apply these lemmas in a relative algebraic closure. Recall invariance under
embeddings (`affineHeight_map`, etc).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-! ## Arithmetic -/

namespace Emb

namespace Budget

variable {f g : Emb K → ℝ} {a b : ℝ}

lemma sum {s : Finset ι} {f : ι → Emb K → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Budget (f i) (a i)) :
    Budget (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, a i) :=
  ⟨light_sum (fun i hi ↦ (hf i hi).light), fun v ↦ Finset.sum_nonneg
    (fun i hi ↦ (hf i hi).nonneg v),
    (mean_sum s f).trans_le (Finset.sum_le_sum fun i hi ↦ (hf i hi).cost)⟩

end Budget

end Emb

section Arithmetic

variable {x y : ι → K}

lemma affineHeight_le_sum_of_cover {J : κ → Type*} {y : ∀ j, J j → K}
    {s : Finset κ} (hy : ∀ j ∈ s, (Set.range (y j)).Finite)
    (h : ∀ i, ∃ j ∈ s, x i ∈ Set.range (y j)) :
    affineHeight x ≤ ∑ j ∈ s, affineHeight (y j) := by
  refine (Budget.sum (fun j hj ↦ budget_logsAff (hy j hj))).aff fun v i ↦ ?_
  obtain ⟨j, hj, k, hk⟩ := h i
  rw [← hk]
  exact (v.abv_le_exp_logsAff (hy j hj) k).trans (exp_le_exp.mpr (Finset.single_le_sum
    (f := fun l ↦ v.logsAff (y l)) (fun l hl ↦ v.logsAff_nonneg (hy l hl)) hj))

end Arithmetic

/-! ## Lower bounds -/

/-! ## Bounds via integrality -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Orbit
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of conjugate families

One often has a good bound on the orbit of the **range** of a family under Galois,
but only a much worse bound on the orbit of the tuple itself (= joint degree).

* `affineHeight_allConjugates`: height bound for *all conjugates jointly*, paying
  only the size of the orbit of the range.
* `Emb.abv_le_conjugateRanges`: local size bound with the same loss.
* `ncard_conjugateRanges_le`: an easy way to bound this loss by a subgroup index.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open IntermediateField

variable {K ι : Type*} [Field K] [CharZero K] {x : ι → K}

lemma conjugateRanges_eq (x : ι → K) :
    conjugateRanges x = Set.range '' conjugateTuples x :=
  Set.range_comp Set.range (fun g : Gal(K/ℚ) ↦ fun i ↦ g (x i))

lemma range_allConjugates (x : ι → K) :
    Set.range (allConjugates x) = ⋃₀ conjugateRanges x := by
  ext
  constructor
  · rintro ⟨⟨g, i⟩, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, i, rfl⟩
  · rintro ⟨_, ⟨g, rfl⟩, i, rfl⟩
    exact ⟨(g, i), rfl⟩

lemma mem_fixingSubgroup_jointField (x : ι → K) (g : Gal(K/ℚ)) :
    g ∈ (jointField x).fixingSubgroup ↔ ∀ i, g (x i) = x i := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h i ↦ h _ (mem_jointField x i), fun h y hy ↦ ?_⟩
  have he : g.toAlgHom.comp (jointField x).val = (jointField x).val := by
    apply adjoin_algHom_ext
    rintro _ ⟨i, rfl⟩
    exact h i
  exact DFunLike.congr_fun he ⟨y, hy⟩

lemma fixingSubgroup_jointField (x : ι → K) :
    (jointField x).fixingSubgroup = MulAction.stabilizer Gal(K/ℚ) x := by
  ext
  rw [mem_fixingSubgroup_jointField, MulAction.mem_stabilizer_iff, funext_iff]
  rfl

open scoped Pointwise in
/-- Equivariance of the range gives a loss at most the subgroup index. -/
lemma ncard_conjugateRanges_le (H : Subgroup Gal(K/ℚ)) [H.FiniteIndex]
    (h : ∀ g ∈ H, ∀ i, g (x i) ∈ Set.range x) :
    (conjugateRanges x).ncard ≤ H.index := by
  have horb : conjugateRanges x = MulAction.orbit Gal(K/ℚ) (Set.range x) := by
    apply congrArg Set.range
    exact funext fun g ↦ Set.range_comp g x
  rw [horb, ← MulAction.index_stabilizer]
  apply Subgroup.index_antitone
  intro g hg
  rw [MulAction.mem_stabilizer_iff]
  show (g : Gal(K/ℚ)) '' Set.range x = _
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact h g hg i
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, h _ (H.inv_mem hg) i, g.apply_symm_apply _⟩

variable [Normal ℚ K]

lemma ncard_conjugateTuples (x : ι → K) :
    (conjugateTuples x).ncard = jointDegree x := by
  have : IsGalois ℚ K := ⟨⟩
  rw [jointDegree_eq, finrank_eq_fixingSubgroup_index, fixingSubgroup_jointField,
    MulAction.index_stabilizer]
  rfl

lemma finite_conjugateTuples (hx : (Set.range x).Finite) : (conjugateTuples x).Finite :=
  Set.finite_of_ncard_pos (by rw [ncard_conjugateTuples]; exact jointDegree_pos hx)

lemma finite_conjugateRanges (hx : (Set.range x).Finite) : (conjugateRanges x).Finite := by
  rw [conjugateRanges_eq]
  exact (finite_conjugateTuples hx).image _

lemma finiteRange_allConjugates (hx : (Set.range x).Finite) :
    (Set.range (allConjugates x)).Finite := by
  rw [range_allConjugates]
  refine (finite_conjugateRanges hx).sUnion ?_
  rintro _ ⟨g, rfl⟩
  exact finiteRange_map hx g

lemma affineHeight_allConjugates (hx : (Set.range x).Finite) :
    affineHeight (allConjugates x) ≤ (conjugateRanges x).ncard * affineHeight x := by
  classical
  let := (finite_conjugateRanges hx).fintype
  choose g hg using (fun s : conjugateRanges x ↦
    show ∃ g : Gal(K/ℚ), Set.range (fun i ↦ g (x i)) = s.val from s.property)
  calc
    _ ≤ ∑ s, affineHeight (fun i ↦ g s (x i)) := by
      refine affineHeight_le_sum_of_cover (fun s _ ↦ finiteRange_map hx (g s)) ?_
      rintro ⟨f, i⟩
      refine ⟨⟨_, f, rfl⟩, Finset.mem_univ _, ?_⟩
      rw [hg]
      exact ⟨i, rfl⟩
    _ = _ := by simp [affineHeight_map]

namespace Emb

lemma exists_comap_eq (v w : Emb K) (h : v.base = w.base) :
    ∃ g : Gal(K/ℚ), v.comap (g : K →+* K) = w := by
  rcases v with ⟨p, κ⟩
  rcases w with ⟨q, σ⟩
  change p = q at h
  subst q
  let := κ.toAlgebra
  exact ⟨σ.toRatAlgHom.restrictNormal' K, congrArg (mk p)
    (RingHom.ext (σ.toRatAlgHom.restrictNormal_commutes K))⟩

lemma logsAff_le_conjugateRanges (v : Emb K) (hx : (Set.range x).Finite) :
    v.logsAff x ≤ (conjugateRanges x).ncard * affineHeight x := by
  have hf := finiteRange_allConjugates hx
  have h (w : Emb K) (hw : w.base = v.base) : v.logsAff x ≤ w.logsAff (allConjugates x) := by
    obtain ⟨g, rfl⟩ := exists_comap_eq w v hw
    exact logsAff_le _ (w.logsAff_nonneg hf) fun i ↦ w.abv_le_exp_logsAff hf (g, i)
  refine le_trans ?_ (affineHeight_allConjugates hx)
  rw [← mean_logsAff hf]
  refine le_trans ?_ (contribution_le_mean v.base (light_logsAff hf)
    (fun w ↦ w.logsAff_nonneg hf))
  obtain ⟨b, hb⟩ := (light_logsAff hf).bounded
  rw [contribution_apply]
  exact (localMean_mem_Icc (fun σ ↦ ⟨h ⟨_, σ⟩ rfl,
    (le_abs_self _).trans (hb ⟨_, σ⟩)⟩)).1

lemma abv_le_conjugateRanges (v : Emb K) (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ Real.exp ((conjugateRanges x).ncard * affineHeight x) :=
  (v.abv_le_exp_logsAff hx i).trans (Real.exp_le_exp.mpr (v.logsAff_le_conjugateRanges hx))

end Emb

lemma Emb.abv_le_index (v : Emb K) (hx : (Set.range x).Finite)
    (H : Subgroup Gal(K/ℚ)) [H.FiniteIndex]
    (h : ∀ g ∈ H, ∀ i, g (x i) ∈ Set.range x) (i : ι) :
    v.abv (x i) ≤ Real.exp (H.index * affineHeight x) :=
  (v.abv_le_conjugateRanges hx i).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ncard_conjugateRanges_le H h))
      (affineHeight_nonneg _)))

section Complex


/-- Specialization for an equivariance condition over a number field in ℂ. -/
lemma Emb.abv_le_numberField (v : Emb qbar) {x : ι → qbar} (hx : (Set.range x).Finite)
    (k : IntermediateField ℚ ℂ) [NumberField k]
    (h : ∀ g ∈ GK k, ∀ i, g (x i) ∈ Set.range x) (i : ι) :
    v.abv (x i) ≤ Real.exp (Module.finrank ℚ k * affineHeight x) := by
  rw [← index_GK]
  exact v.abv_le_index hx (GK k) h i

end Complex

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_PowerSeries
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height of polynomial expressions in power series

If a family of power series has joint affine height through degree n at most
A + Bn, applying integer polynomials of degree d costs (apart from archimedean
overheads) dA + Bn times the appropriate harmonic factor on the second term:
instead of d separate charges for a full through-degree-n list, sort the
orders of the participating coefficients. Their sum is at most n.

Includes local and global versions.
-/

section
noncomputable section

open Finset

namespace OAI.NumberTheory.Transcendence.Arith

open Real
open scoped MvPolynomialNorm

variable {ι κ K : Type*}

/-- If the orders sum to at most n, they can be arranged so that the i-th is
at most floor(n/i), counting from 1. -/
lemma exists_sorted_orders [Fintype ι] {n : ℕ} (f : ι → ℕ) (h : ∑ i, f i ≤ n) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, ∀ i, f (e i) ≤ n / (i.val + 1) := by
  let a := (Fintype.equivFin ι).symm
  let g := OrderDual.toDual ∘ f ∘ a
  let e := (Tuple.sort g).trans a
  have he : Antitone (f ∘ e) := Tuple.monotone_sort g
  refine ⟨e, fun i => (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
  calc
    _ = ∑ _j ∈ Iic i, f (e i) := by simp [mul_comm]
    _ ≤ ∑ j ∈ Iic i, f (e j) := sum_le_sum fun _ hj => he (mem_Iic.mp hj)
    _ ≤ ∑ j, f (e j) := sum_le_sum_of_subset (subset_univ _)
    _ ≤ n := (e.sum_comp f).trans_le h

namespace Emb

variable [Field K] (v : Emb K)

lemma abv_sum_intCast_mul_le {s : Finset ι} {c : ι → ℤ} {x : ι → K} {a b : ℝ}
    (hb : ∑ i ∈ s, ‖c i‖ ≤ exp b)
    (h : ∀ i ∈ s, v.abv (x i) ≤ exp a) :
    v.abv (∑ i ∈ s, (c i : K) * x i) ≤ exp (v.arch b + a) := by
  by_cases hv : v.base = none
  · rw [arch, ite_eq_left hv, exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (exp_nonneg _))
    rw [sum_mul]
    refine (v.abv.sum_le ..).trans (sum_le_sum fun i hi => ?_)
    rw [map_mul, v.abv_intCast_of_base hv]
    exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)
  · have ha : v.arch b = v.arch (log s.card) := by simp [arch, hv]
    rw [ha]
    refine v.abv_sum_le fun i hi => ?_
    rw [map_mul]
    have hint : v.abv (c i : K) ≤ 1 :=
      (v.isNonarchimedean hv).apply_intCast_le_one
    exact (mul_le_of_le_one_left (v.abv.nonneg _) hint).trans (h i hi)

variable {d n : ℕ} {b : ℕ → ℝ} {B : ℝ}

/-- Cost of a d-factor product with individual grades summing to at most n. -/
lemma abv_gradedProd_le [Fintype ι] {x : ι → K} (f : ι → ℕ)
    (hd : Fintype.card ι ≤ d) (hf : ∑ i, f i ≤ n)
    (hb : ∀ k < d, 0 ≤ b k)
    (hx : ∀ k < d, ∀ i, f i ≤ n / (k+1) → v.abv (x i) ≤ exp (b k + B * f i)) :
    v.abv (∏ i, x i) ≤ exp ((∑ k ∈ range d, b k) + B * (∑ i, f i : ℕ)) := by
  obtain ⟨e, he⟩ := exists_sorted_orders f hf
  rw [← e.prod_comp x]
  calc
    _ ≤ exp (∑ k : Fin (Fintype.card ι), (b k.val + B * f (e k))) :=
      v.abv_prod_le fun k _ => hx _ (k.isLt.trans_le hd) _ (he k)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, e.sum_comp, Fin.sum_univ_eq_sum_range]
      exact exp_le_exp.mpr (add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono hd)
        fun k hk _ => hb k (mem_range.mp hk)) le_rfl)

lemma abv_coeff_prod_le [Fintype ι] {x : ι → PowerSeries K}
    (hd : Fintype.card ι ≤ d) (hb : ∀ k < d, 0 ≤ b k)
    (hx : ∀ k < d, ∀ i j, j ≤ n / (k+1) →
      v.abv (PowerSeries.coeff j (x i)) ≤ exp (b k + B * j))
    {m : ℕ} (hm : m ≤ n) :
    v.abv (PowerSeries.coeff m (∏ i, x i)) ≤
      exp (v.arch (d + n) + ((∑ k ∈ range d, b k) + B * m)) := by
  classical
  rw [PowerSeries.coeff_prod]
  apply v.abv_sum_le_of_card
  · rw [card_finsuppAntidiag_nat_eq_choose, card_univ]
    calc
      _ ≤ ((2^(d+n) : ℕ) : ℝ) := Nat.cast_le.mpr ((Nat.choose_le_two_pow ..).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
      _ ≤ _ := by
        rw [Nat.cast_pow, ← Nat.cast_add, ← mul_one (↑(d+n) : ℝ), exp_nat_mul]
        have : ((2:ℕ):ℝ) ≤ exp 1 := by simpa [one_add_one_eq_two] using add_one_le_exp (1:ℝ)
        exact pow_le_pow_left₀ (by positivity) this _
  · intro f hf
    have he := (mem_finsuppAntidiag.mp hf).1
    have h := v.abv_gradedProd_le f hd (he.trans_le hm) hb
      fun k hk i => hx k hk i (f i)
    rwa [he] at h

lemma abv_coeff_aeval_le {x : ι → PowerSeries K}
    (hb : ∀ k < d, 0 ≤ b k)
    (hx : ∀ k < d, ∀ i j, j ≤ n / (k+1) →
      v.abv (PowerSeries.coeff j (x i)) ≤ exp (b k + B * j))
    {p : MvPolynomial ι ℤ} {h : ℝ}
    (hd : p.totalDegree ≤ d) (hp : ‖p‖ ≤ exp h)
    {m : ℕ} (hm : m ≤ n) :
    v.abv (PowerSeries.coeff m (MvPolynomial.aeval x p)) ≤
      exp (v.arch (h + d + n) + ((∑ k ∈ range d, b k) + B * m)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum,
    add_assoc h, arch_add, add_assoc]
  have hk (z : ℤ) (q : PowerSeries K) :
      PowerSeries.coeff m (algebraMap ℤ (PowerSeries K) z * q) =
        (z:K) * PowerSeries.coeff m q := by rw [eq_intCast, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  simp only [hk]
  apply v.abv_sum_intCast_mul_le
  · rwa [← MvPolynomial.norm_eq_sum]
  · intro f hf
    let y (i : Σ j : f.support, Fin (f j)) := x i.fst
    have he : ∏ j ∈ f.support, x j ^ f j = ∏ i, y i := by
      simpa [Fintype.prod_sigma, y] using (prod_attach f.support (fun j => x j ^ f j)).symm
    rw [he]
    apply v.abv_coeff_prod_le _ hb (fun k hk i => hx k hk i.fst) hm
    simpa [Fintype.card_sigma] using ((sum_attach f.support f).trans_le
      ((MvPolynomial.le_totalDegree hf).trans hd))

/-- If a linear bound is available in this absolute value, no harmonic sum
is needed. The slope need not be positive. -/
lemma abv_coeff_aeval_le_linear {x : ι → PowerSeries K} {A : ℝ}
    (hA : 0 ≤ A)
    (hx : ∀ i j, j ≤ n → v.abv (PowerSeries.coeff j (x i)) ≤ exp (A + B * j))
    {p : MvPolynomial ι ℤ} {h : ℝ}
    (hd : p.totalDegree ≤ d) (hp : ‖p‖ ≤ exp h) :
    v.abv (PowerSeries.coeff n (MvPolynomial.aeval x p)) ≤
      exp (v.arch (h + d + n) + (d * A + B * n)) := by
  simpa using (v.abv_coeff_aeval_le (b := fun _ => A) (B := B) (fun _ _ => hA)
    (fun _ _ i j hj => hx i j (hj.trans (Nat.div_le_self ..))) hd hp le_rfl)

end Emb

open Emb
variable [Field K]

lemma norm_map_coeff_aeval_le (σ : K →+* ℂ) {x : ι → PowerSeries K} {A B : ℝ} {d n : ℕ}
    (hA : 0 ≤ A)
    (hx : ∀ i j, j ≤ n → ‖σ (PowerSeries.coeff j (x i))‖ ≤ exp (A + B * j))
    {p : MvPolynomial ι ℤ} {h : ℝ}
    (hd : p.totalDegree ≤ d) (hp : ‖p‖ ≤ exp h) :
    ‖σ (PowerSeries.coeff n (MvPolynomial.aeval x p))‖ ≤
      exp (h + d + n + (d * A + B * n)) :=
  abv_coeff_aeval_le_linear ⟨none, σ⟩ hA hx hd hp

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Exponent_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exponent API

Basic tools for proving and translating between exponent bounds.

`MinLower` and `MinUpper` are the two halves of `HasMinAsymptotic`;
lower bounds correspond to *upper* bounds on approximation exponents.
-/

section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter

variable {α : Type*} {P : α → Prop} {height error : α → ℝ} {r : ℝ}

lemma HasMinAsymptotic.lower (h : HasMinAsymptotic P height error r) :
    MinLower P height error r := by
  intro w hw
  filter_upwards [h _ (sub_pos.mpr hw)] with H hH
  rw [show -w = -r - (w-r) by ring]
  exact hH.1

lemma HasMinAsymptotic.upper (h : HasMinAsymptotic P height error r) :
    MinUpper P height error r := by
  intro w hw
  filter_upwards [h _ (sub_pos.mpr hw)] with H hH
  rw [show -w = -r + (r-w) by ring]
  exact hH.2

lemma MinLower.asymptotic (lo : MinLower P height error r) (hi : MinUpper P height error r) :
    HasMinAsymptotic P height error r := by
  intro ε hε
  simpa only [neg_add', neg_sub', sub_eq_add_neg, neg_neg] using
    (lo (r+ε) (by linarith)).and (hi (r-ε) (by linarith))

lemma MinLower.error_pos (h : MinLower P height error r) {x : α} (hx : P x) : 0 < error x := by
  obtain ⟨w,hw⟩ := exists_gt r
  obtain ⟨H,hH,h0,hxH⟩ := ((h w hw).and ((eventually_gt_atTop 0).and
    (eventually_ge_atTop (height x)))).exists
  exact (Real.rpow_pos_of_pos h0 _).trans_le (hH x hx hxH)

/-! ## Constants -/

lemma eventually_mul_rpow_lt_mul_rpow {a b : ℝ} (h : a < b) (C : ℝ) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ H : ℝ in atTop, C * H ^ a < D * H ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually
      (eventually_gt_atTop (C / D)), eventually_gt_atTop 0] with H hH h0
  rw [Real.rpow_sub h0, div_lt_div_iff₀ hD (Real.rpow_pos_of_pos h0 _)] at hH
  rwa [mul_comm D]

lemma eventually_mul_rpow_lt {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ H : ℝ in atTop, C * H ^ a < H ^ b := by
  simpa using eventually_mul_rpow_lt_mul_rpow h C one_pos

lemma eventually_lt_mul_rpow {a b D : ℝ} (h : a < b) (hD : 0 < D) :
    ∀ᶠ H : ℝ in atTop, H ^ a < D * H ^ b := by
  simpa using eventually_mul_rpow_lt_mul_rpow h 1 hD

lemma MinLower.of_const (h : ∀ w : ℝ, r < w → ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop,
    ∀ x, P x → height x ≤ H → C * H ^ (-w) ≤ error x) : MinLower P height error r := by
  intro w hw
  obtain ⟨v,hrv,hv⟩ := exists_between hw
  obtain ⟨C,hC,h⟩ := h v hrv
  filter_upwards [h, eventually_lt_mul_rpow (neg_lt_neg hv) hC] with H hH hC x hx hxH
  exact hC.le.trans (hH x hx hxH)

/-! ## Finite levels -/

lemma infinite_verify {p : α → Prop} (h : ∀ B : ℝ, ∃ x, p x ∧ B < height x) :
    {x | p x}.Infinite := by
  intro hf
  obtain ⟨B,hB⟩ := (hf.image height).bddAbove
  obtain ⟨x,hx,hxB⟩ := h B
  exact hxB.not_ge (hB ⟨x,hx,rfl⟩)

namespace FiniteLevels

lemma of_image {β : Type*} {Q : β → Prop} {height' : β → ℝ} (h : FiniteLevels Q height')
    (f : β → α) (hf : ∀ x, P x → ∃ y, Q y ∧ height' y ≤ height x ∧ f y = x) :
    FiniteLevels P height := by
  intro H
  refine ((h H).image f).subset ?_
  rintro x ⟨hx,hxH⟩
  obtain ⟨y,hy,hyx,rfl⟩ := hf x hx
  exact ⟨y,⟨hy,hyx.trans hxH⟩,rfl⟩

lemma exists_tall (h : FiniteLevels P height) {p : α → Prop}
    (hi : {x | P x ∧ p x}.Infinite) (B : ℝ) :
    ∃ x, P x ∧ p x ∧ B < height x := by
  obtain ⟨x,⟨hx,hp⟩,h'⟩ := hi.exists_notMem_finite (h B)
  exact ⟨x,hx,hp,lt_of_not_ge fun hxB ↦ h' ⟨hx,hxB⟩⟩

lemma positive_min (h : FiniteLevels P height) (hp : ∀ x, P x → 0 < error x) (B : ℝ) :
    ∃ c > (0 : ℝ), ∀ x, P x → height x ≤ B → c ≤ error x := by
  by_cases hn : {x | P x ∧ height x ≤ B}.Nonempty
  · obtain ⟨x,hx,hmin⟩ := Set.exists_min_image _ error (h B) hn
    exact ⟨_,hp _ hx.1,fun _ hy hyB ↦ hmin _ ⟨hy,hyB⟩⟩
  · exact ⟨1,one_pos,fun _ hx hxB ↦ (hn ⟨_,hx,hxB⟩).elim⟩

end FiniteLevels

/-! ## Uniform exponents -/

lemma le_uniformExponent (h : ∀ᶠ H : ℝ in atTop, ∃ x, P x ∧ height x ≤ H ∧ error x < H ^ (-r)) :
    (r : EReal) ≤ uniformExponent P height error :=
  le_iSup₂_of_le r h le_rfl

lemma uniformExponent_eq_weak :
    uniformExponent P height error = uniformExponentWeak P height error := by
  apply le_antisymm
  · refine iSup₂_le fun w h ↦ le_iSup₂_of_le w ?_ le_rfl
    filter_upwards [h] with H hH
    obtain ⟨x,hx,hxH,herr⟩ := hH
    exact ⟨x,hx,hxH,herr.le⟩
  · refine iSup₂_le fun w h ↦ le_of_not_gt fun hlt ↦ ?_
    obtain ⟨v,hv,hvw⟩ := EReal.exists_between_coe_real hlt
    apply hv.not_ge
    apply le_uniformExponent
    filter_upwards [h, eventually_gt_atTop 1] with H hH hp
    obtain ⟨x,hx,hxH,herr⟩ := hH
    exact ⟨x,hx,hxH,herr.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hp
      (neg_lt_neg (EReal.coe_lt_coe_iff.mp hvw)))⟩

lemma MinUpper.le_uniform (h : MinUpper P height error r) :
    (r : EReal) ≤ uniformExponent P height error := by
  rw [uniformExponent_eq_weak]
  by_contra! hlt
  obtain ⟨w,hw,hwr⟩ := EReal.exists_between_coe_real hlt
  exact hw.not_ge (le_iSup₂_of_le w (h w (EReal.coe_lt_coe_iff.mp hwr)) le_rfl)

lemma MinLower.uniform_le (h : MinLower P height error r) :
    uniformExponent P height error ≤ r := by
  refine iSup₂_le fun w hw ↦ EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hwr ↦ ?_)
  obtain ⟨H,hH,x,hx,hxH,herr⟩ := ((h w hwr).and hw).exists
  exact herr.not_ge (hH x hx hxH)

lemma HasMinAsymptotic.uniform (h : HasMinAsymptotic P height error r) :
    uniformExponent P height error = r :=
  h.lower.uniform_le.antisymm h.upper.le_uniform

/-! ## Ordinary exponents -/

lemma le_ordinaryExponent (h : {x | P x ∧ error x < height x ^ (-r)}.Infinite) :
    (r : EReal) ≤ ordinaryExponent P height error :=
  le_iSup₂_of_le r h le_rfl

/-- For proving a lower bound it's enough to produce solutions at arbitrarily
large heights, even with constant losses. -/
lemma le_ordinaryExponent_of_arbitrarily
    (h : ∃ C : ℝ, ∀ B : ℝ, ∃ x, P x ∧ B < height x ∧ error x ≤ C * height x ^ (-r)) :
    (r : EReal) ≤ ordinaryExponent P height error := by
  by_contra! hlt
  obtain ⟨C,h⟩ := h
  obtain ⟨w,hw,hwr⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    (eventually_mul_rpow_lt (neg_lt_neg (EReal.coe_lt_coe_iff.mp hwr)) C)
  apply hw.not_ge
  apply le_ordinaryExponent
  apply infinite_verify (height := height)
  intro B
  obtain ⟨x,hx,hxB,herr⟩ := h (max A B)
  exact ⟨x, ⟨hx,herr.trans_lt (hA _ ((le_max_left ..).trans hxB.le))⟩,
    (le_max_right ..).trans_lt hxB⟩

lemma ordinaryExponent_eq_weak (hf : FiniteLevels P height) :
    ordinaryExponent P height error = ordinaryExponentWeak P height error := by
  apply le_antisymm
  · refine iSup₂_le fun w h ↦ le_iSup₂_of_le w ?_ le_rfl
    apply Set.Infinite.mono _ h
    rintro x ⟨hx,hx'⟩
    exact ⟨hx,hx'.le⟩
  · refine iSup₂_le fun w h ↦ le_ordinaryExponent_of_arbitrarily ⟨1, fun B ↦ ?_⟩
    obtain ⟨x,hx,herr,hxB⟩ := hf.exists_tall h B
    exact ⟨x,hx,hxB,by rwa [one_mul]⟩

lemma MinLower.ordinary_le (h : MinLower P height error r) (hf : FiniteLevels P height) :
    ordinaryExponent P height error ≤ r := by
  refine iSup₂_le fun w hw ↦ EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hwr ↦ ?_)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (h w hwr)
  obtain ⟨x,hx,herr,hxA⟩ := hf.exists_tall hw A
  exact herr.not_ge (hA _ hxA.le x hx le_rfl)

lemma exists_of_lt_ordinaryExponent (h : (r : EReal) < ordinaryExponent P height error)
    (hf : FiniteLevels P height) (B : ℝ) :
    ∃ x, P x ∧ B < height x ∧ error x < height x ^ (-r) := by
  obtain ⟨w,hw⟩ := lt_iSup_iff.mp h
  obtain ⟨hi,hr⟩ := lt_iSup_iff.mp hw
  obtain ⟨x,hx,herr,hxB⟩ := hf.exists_tall hi (max B 1)
  rw [max_lt_iff] at hxB
  exact ⟨x,hx,hxB.1,herr.trans (Real.rpow_lt_rpow_of_exponent_lt hxB.2
    (neg_lt_neg (EReal.coe_lt_coe_iff.mp hr)))⟩

lemma uniform_le_ordinary (hf : FiniteLevels P height) (hp : ∀ x, P x → 0 < error x)
    (hw : 0 < uniformExponent P height error) :
    uniformExponent P height error ≤ ordinaryExponent P height error := by
  by_contra! hlt
  obtain ⟨v,hv⟩ := lt_iSup_iff.mp (max_lt hw hlt)
  obtain ⟨hi,hv'⟩ := lt_iSup_iff.mp hv
  rw [max_lt_iff, EReal.coe_pos] at hv'
  apply hv'.2.not_ge
  apply le_ordinaryExponent
  apply infinite_verify (height := height)
  intro B
  obtain ⟨c,hc,hmin⟩ := hf.positive_min hp (max 0 B)
  obtain ⟨H,hc',x,hx,hxH,herr⟩ :=
    (((tendsto_rpow_neg_atTop hv'.1).eventually (gt_mem_nhds hc)).and hi).exists
  have hxB : max 0 B < height x :=
    lt_of_not_ge fun h ↦ (herr.trans hc').not_ge (hmin x hx h)
  rw [max_lt_iff] at hxB
  exact ⟨x,⟨hx,herr.trans_le (Real.rpow_le_rpow_of_nonpos hxB.1 hxH
    (neg_nonpos.mpr hv'.1.le))⟩,hxB.2⟩

lemma MinUpper.le_ordinary (h : MinUpper P height error r)
    (hf : FiniteLevels P height) (hp : ∀ x, P x → 0 < error x) (hr : 0 < r) :
    (r : EReal) ≤ ordinaryExponent P height error :=
  h.le_uniform.trans (uniform_le_ordinary hf hp ((EReal.coe_pos.mpr hr).trans_le h.le_uniform))

lemma HasMinAsymptotic.ordinary (h : HasMinAsymptotic P height error r)
    (hf : FiniteLevels P height) (hr : 0 < r) :
    ordinaryExponent P height error = r :=
  (h.lower.ordinary_le hf).antisymm (h.upper.le_ordinary hf (fun _ ↦ h.lower.error_pos) hr)

/-! ## Transfer -/

section

variable {β : Type*} {Q : β → Prop} {height' error' : β → ℝ}

lemma MinLower.transfer (h : MinLower P height error r)
    (hf : ∀ y, Q y → ∃ x, P x ∧ height x ≤ height' y ∧ error x ≤ error' y) :
    MinLower Q height' error' r := by
  intro w hw
  filter_upwards [h w hw] with H hH y hy hyH
  obtain ⟨x,hx,hxy,herr⟩ := hf y hy
  exact (hH x hx (hxy.trans hyH)).trans herr

lemma MinUpper.transfer (h : MinUpper P height error r)
    (hf : ∀ x, P x → ∃ y, Q y ∧ height' y ≤ height x ∧ error' y ≤ error x) :
    MinUpper Q height' error' r := by
  intro w hw
  filter_upwards [h w hw] with H hH
  obtain ⟨x,hx,hxH,hxw⟩ := hH
  obtain ⟨y,hy,hyx,herr⟩ := hf x hx
  exact ⟨y,hy,hyx.trans hxH,herr.trans hxw⟩

lemma HasMinAsymptotic.transfer (h : HasMinAsymptotic P height error r)
    (lo : ∀ y, Q y → ∃ x, P x ∧ height x ≤ height' y ∧ error x ≤ error' y)
    (hi : ∀ x, P x → ∃ y, Q y ∧ height' y ≤ height x ∧ error' y ≤ error x) :
    HasMinAsymptotic Q height' error' r :=
  (h.lower.transfer lo).asymptotic (h.upper.transfer hi)

lemma MinLower.transfer_scaled (h : MinLower P height error r) {A C : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hf : ∀ y, Q y → ∃ x, P x ∧ height x ≤ A * height' y ∧ error x ≤ C * error' y) :
    MinLower Q height' error' r := by
  apply of_const
  intro w hw
  refine ⟨C⁻¹ * A ^ (-w), by positivity, ?_⟩
  have ht : Tendsto (fun H ↦ A * H) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hA).mpr tendsto_id
  filter_upwards [ht.eventually (h w hw), eventually_ge_atTop 0] with H hH hpos y hy hyH
  obtain ⟨x,hx,hxy,herr⟩ := hf y hy
  rw [mul_assoc, ← Real.mul_rpow hA.le hpos, inv_mul_le_iff₀ hC]
  exact (hH x hx (hxy.trans (mul_le_mul_of_nonneg_left hyH hA.le))).trans herr

end

/-! ## Mahler exponents -/

variable {z : ℂ}

lemma mahlerType_le (h : ∀ᶠ d in atTop, mahlerExponent z d ≤ ((r * d : ℝ) : EReal)) :
    mahlerType z ≤ r := by
  refine limsup_le_of_le (h := ?_)
  filter_upwards [h, eventually_gt_atTop 0] with d hd hdpos
  rw [EReal.div_le_iff_le_mul (by exact_mod_cast hdpos) (by exact_mod_cast EReal.coe_ne_top (d : ℝ)), mul_comm]
  exact_mod_cast hd

lemma le_mahlerType (h : ∀ᶠ d : ℕ in atTop, ((r * d : ℝ) : EReal) ≤ mahlerExponent z d) :
    (r : EReal) ≤ mahlerType z := by
  rw [← limsup_const (f := (atTop : Filter ℕ)) (r : EReal)]
  refine limsup_le_limsup ?_
  filter_upwards [h, eventually_gt_atTop 0] with d hd hdpos
  rw [EReal.le_div_iff_mul_le (by exact_mod_cast hdpos) (by exact_mod_cast EReal.coe_ne_top (d : ℝ))]
  exact_mod_cast hd

lemma mahlerType_eq_one_of_forall (h : ∀ d : ℕ, 1 ≤ d → mahlerExponent z d = d) :
    mahlerType z = 1 := by
  have he : ∀ᶠ d in atTop, mahlerExponent z d = (((1:ℝ) * d : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with d hd
    simpa using h d hd
  rw [← EReal.coe_one]
  exact (mahlerType_le (he.mono fun _ ↦ le_of_eq)).antisymm
    (le_mahlerType (he.mono fun _ ↦ ge_of_eq))

end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Approx_Height
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomials, coefficient vectors and naive heights

Support for approximation in fixed degree, including finite sets of bounded
height, and a height bound at a root via Mahler measure.
-/

section
noncomputable section
open Polynomial

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx

/-! ## Coefficient vectors -/

variable {d : ℕ}

section
variable {R S : Type*} [Semiring R] [Semiring S]

open scoped Classical

lemma ofVec_injective (d : ℕ) : Function.Injective (ofVec (d := d) (R := R)) :=
  injective_ofFn _

lemma ofVec_eq_zero {v : Vec d R} : ofVec v = 0 ↔ v = 0 :=
  map_eq_zero_iff _ (ofVec_injective d)

lemma natDegree_ofVec_le (v : Vec d R) : (ofVec v).natDegree ≤ d :=
  Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) v)

lemma ofVec_toFn {f : R[X]} (hf : f.natDegree ≤ d) : ofVec (toFn (d+1) f) = f :=
  ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le hf)

lemma ofVec_sum (v : Vec d R) : ofVec v = ∑ i, monomial i.val (v i) :=
  ofFn_eq_sum_monomial v

end

lemma aeval_ofVec {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (x : S) (v : Vec d R) :
    aeval x (ofVec v) = ∑ i, algebraMap R S (v i) * x ^ i.val := by
  simp [ofVec_sum]

/-! ## supNorm -/

section
variable {R : Type*} [NormedRing R]

lemma supNorm_le_iff {f : R[X]} {C : ℝ} : f.supNorm ≤ C ↔ ∀ i, ‖f.coeff i‖ ≤ C := by
  refine ⟨fun h i ↦ (f.le_supNorm i).trans h, fun h ↦ ?_⟩
  obtain ⟨i, hi⟩ := f.exists_eq_supNorm
  exact hi.trans_le (h i)

lemma norm_toFn_le (f : R[X]) (n : ℕ) : ‖toFn n f‖ ≤ f.supNorm :=
  (pi_norm_le_iff_of_nonneg f.supNorm_nonneg).mpr fun i ↦ f.le_supNorm i

lemma norm_toFn {f : R[X]} (hf : f.natDegree ≤ d) :
    ‖toFn (d+1) f‖ = f.supNorm := by
  refine (norm_toFn_le ..).antisymm (supNorm_le_iff.mpr fun i ↦ ?_)
  by_cases hi : i < d+1
  · exact norm_le_pi_norm (toFn (d+1) f) ⟨i, hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < i by omega), norm_zero]
    exact norm_nonneg _

@[simp] lemma supNorm_ofVec (v : Vec d R) : (ofVec v).supNorm = ‖v‖ := by
  rw [← norm_toFn (natDegree_ofVec_le v), toFn_ofVec]

end

lemma one_le_supNorm {f : ℤ[X]} (hf : f ≠ 0) : 1 ≤ f.supNorm := by
  refine le_trans ?_ (f.le_supNorm f.natDegree)
  change _ ≤ ‖f.leadingCoeff‖
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hf)

lemma finite_supNorm_le (d : ℕ) (H : ℝ) :
    {f : ℤ[X] | f.natDegree ≤ d ∧ f.supNorm ≤ H}.Finite :=
  (((isCompact_closedBall (0 : Vec d ℤ) H).finite_of_discrete).image ofVec).subset <| by
    rintro f ⟨hd, hH⟩
    exact ⟨toFn _ f, by simpa [Metric.mem_closedBall, norm_toFn hd], ofVec_toFn hd⟩

/-! ### Height bounds for divisors -/

/-! ## primitiveMinpoly -/

variable {K : Type*} [Field K] [CharZero K] {x : K}

lemma intMap_injective : Function.Injective (algebraMap ℤ K) := Int.cast_injective

lemma map_int_ne_zero {f : ℤ[X]} (hf : f ≠ 0) : f.map (algebraMap ℤ K) ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_map_of_injective intMap_injective,
    map_ne_zero_iff _ intMap_injective]
  exact leadingCoeff_ne_zero.mpr hf

lemma isAlgebraic_of_aeval_eq_zero {f : ℤ[X]} (hf : f ≠ 0) (h : aeval x f = 0) :
    IsAlgebraic ℚ x :=
  ⟨f.map (algebraMap ℤ ℚ), map_int_ne_zero hf, by rw [aeval_map_algebraMap]; exact h⟩

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Exponent_First
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# First bounds on polynomial exponents

* The degree one Mahler exponent and irrationality.
* Elementary Dirichlet bound via pigeonholing boxes, for real
  and complex targets.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Polynomial CurvePeriods.Approx Filter

lemma mahler_levels (z : ℂ) (d : ℕ) : FiniteLevels (mahlerCandidate z d) supNorm :=
  fun H ↦ (finite_supNorm_le d H).subset fun _ hf ↦ ⟨hf.1.1,hf.2⟩

lemma ofReal_aeval (x : ℝ) (f : ℤ[X]) :
    (aeval x f : ℝ) = aeval (x : ℂ) f := by
  exact (aeval_algebraMap_apply ℂ x f).symm

lemma mahlerCandidate_real (x : ℝ) (d : ℕ) :
    mahlerCandidate x d = (fun f ↦ aeval x f ≠ 0 ∧ f.natDegree ≤ d) := by
  ext f
  rw [mahlerCandidate, ← ofReal_aeval]
  simp [and_comm]

lemma mahlerError_real (x : ℝ) :
    mahlerError x = (fun f ↦ |aeval x f|) := by
  ext f
  rw [mahlerError, ← ofReal_aeval, Complex.norm_real, Real.norm_eq_abs]

lemma mahlerCandidate_transcendental {z : ℂ} (h : Transcendental ℚ z) (d : ℕ) :
    mahlerCandidate z d = (fun f ↦ f ≠ 0 ∧ f.natDegree ≤ d) := by
  ext f
  exact ⟨fun ⟨hd,hf⟩ ↦ ⟨by rintro rfl; simp at hf,hd⟩,
    fun ⟨hf,hd⟩ ↦ ⟨hd,fun e ↦ h (isAlgebraic_of_aeval_eq_zero hf e)⟩⟩

lemma mahler_of_asymptotic {z : ℂ} {d : ℕ} {w : ℝ} (hw : 0 < w)
    (h : HasMinAsymptotic (mahlerCandidate z d) supNorm (mahlerError z) w) :
    mahlerExponent z d = w ∧ mahlerUniformExponent z d = w :=
  ⟨h.ordinary (mahler_levels _ _) hw, h.uniform⟩

/-! ## Irrationality exponent -/

variable {x p : ℝ}

lemma le_irrationalityExponent (h : LiouvilleWith p x) :
    (p : EReal) ≤ irrationalityExponent x := by
  by_contra! hlt
  obtain ⟨q,hq,hqp⟩ := EReal.exists_between_coe_real hlt
  exact hq.not_ge (le_iSup₂_of_le q
    (h.frequently_lt_rpow_neg (EReal.coe_lt_coe_iff.mp hqp)) le_rfl)

lemma one_le_irrationalityExponent (x : ℝ) : 1 ≤ irrationalityExponent x :=
  le_irrationalityExponent (liouvilleWith_one x)

lemma irrationalityExponent_eq (x : ℝ) :
    irrationalityExponent x = ⨆ p : ℝ, ⨆ (_ : LiouvilleWith p x), (p : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun _ ↦ le_irrationalityExponent)
  refine iSup₂_le fun p h ↦ le_iSup₂_of_le p ?_ le_rfl
  refine ⟨1,h.mono ?_⟩
  intro n hn
  rwa [one_div, ← Real.rpow_neg (Nat.cast_nonneg n)]

private lemma lin_degree (a b : ℤ) : (lin a b).natDegree ≤ 1 :=
  (natDegree_sub_le ..).trans (max_le
    ((natDegree_mul_le).trans (by simp)) (by simp))

private lemma lin_eval (a b : ℤ) (x : ℝ) :
    aeval x (lin a b) = a * x - b := by
  rw [lin, map_sub, map_mul, aeval_C, aeval_X, aeval_C]
  rfl

private lemma lin_height (a b : ℤ) : (lin a b).supNorm = max |(a : ℝ)| |(b : ℝ)| := by
  have h0 : ‖(lin a b).coeff 0‖ = |(b : ℝ)| := by
    rw [lin, coeff_sub, coeff_mul_X_zero, coeff_C_zero, zero_sub, norm_neg, Int.norm_eq_abs]
  have h1 : ‖(lin a b).coeff 1‖ = |(a : ℝ)| := by
    rw [lin, coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C, ite_eq_right one_ne_zero,
      sub_zero, Int.norm_eq_abs]
  refine le_antisymm (supNorm_le_iff.mpr ?_) (max_le (h1.ge.trans (le_supNorm ..))
    (h0.ge.trans (le_supNorm ..)))
  rintro (_|_|i)
  · exact h0.le.trans (le_max_right ..)
  · exact h1.le.trans (le_max_left ..)
  · rw [coeff_eq_zero_of_natDegree_lt ((lin_degree ..).trans_lt (by omega)), norm_zero]
    exact (abs_nonneg _).trans (le_max_left ..)

private lemma height_control (n b : ℝ) {D : ℝ} (hD : 0 ≤ D) (hn : 0 ≤ n)
    (h : |n * x - b| ≤ D) :
    max n |b| ≤ (|x|+1)*n + D := by
  have hb : |b| ≤ |x| * n + D := by
    calc
      _ ≤ |n*x| + |n*x-b| := by simpa using abs_sub (n*x) (n*x-b)
      _ ≤ _ := by rw [abs_mul, abs_of_nonneg hn, mul_comm n]; gcongr
  rw [add_mul, one_mul]
  exact max_le (by linarith [mul_nonneg (abs_nonneg x) hn]) (hb.trans (by linarith))

private lemma trace_lin (x : ℝ) (f : ℤ[X]) (hf : f.natDegree ≤ 1) :
    ∃ (n : ℕ) (m : ℤ), f.supNorm = max (n : ℝ) |(m : ℝ)| ∧
      |aeval x f| = |n*x - m| := by
  obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hf
  rw [show C a * X + C b = lin a (-b) by rw [lin,map_neg,sub_neg_eq_add]]
  generalize -b = b
  rw [lin_height, lin_eval]
  have hcast : (a.natAbs : ℝ) = |(a : ℝ)| := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rcases le_total 0 (a : ℝ) with ha | ha
  · exact ⟨a.natAbs,b, by rw [hcast, abs_of_nonneg ha]; exact ⟨rfl,rfl⟩⟩
  · refine ⟨a.natAbs,-b,?_⟩
    rw [hcast, Int.cast_neg, abs_neg, abs_of_nonpos ha, neg_mul, neg_sub_neg]
    exact ⟨rfl, abs_sub_comm ..⟩

private lemma error_iff {n : ℕ} {m : ℤ} {w C : ℝ} (hn : 0 < (n : ℝ)) :
    (x ≠ m / n ∧ |x - m / n| < C / (n:ℝ) ^ (1+w)) ↔
      0 < |n*x - m| ∧ |n*x - m| < C * (n:ℝ) ^ (-w) := by
  rw [← mul_lt_mul_iff_right₀ hn, ← sub_ne_zero, ← abs_pos, ← mul_pos_iff_of_pos_left hn]
  have h : n * |x - m / n| = |n*x - m| := by
    nth_rw 1 [← abs_of_pos hn]
    rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hn.ne']
  rw [h, Real.rpow_add hn, Real.rpow_one, Real.rpow_neg hn.le]
  rw [div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ hn.ne', div_eq_mul_inv]

private lemma le_mahler_one {w : ℝ} (hw : 0 ≤ w) (hl : LiouvilleWith (1+w) x) :
    (w : EReal) ≤ mahlerExponent x 1 := by
  change (w : EReal) ≤ ordinaryExponent (mahlerCandidate x 1) supNorm (mahlerError x)
  rw [mahlerCandidate_real, mahlerError_real]
  obtain ⟨C,hC,hfreq⟩ := hl.exists_pos
  let A := |x| + 1 + C
  have hA : 0 < A := by unfold A; positivity
  apply le_ordinaryExponent_of_arbitrarily
  refine ⟨C * A ^ w, fun B ↦ ?_⟩
  obtain ⟨n,⟨hn,m,hm⟩,hB⟩ := (hfreq.and_eventually (tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop B))).exists
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  obtain ⟨hp,herr⟩ := (error_iff hn0).mp hm
  have hC' := herr.le.trans (mul_le_of_le_one_right hC.le
    (Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr hw)))
  refine ⟨lin n m, ?_⟩
  rw [lin_height, lin_eval, Int.cast_natCast, abs_of_pos hn0]
  refine ⟨⟨abs_pos.mp hp, lin_degree ..⟩, hB.trans_le (le_max_left ..), herr.le.trans ?_⟩
  have hhi : max (n : ℝ) |(m : ℝ)| ≤ A * n :=
    (height_control _ _ hC.le hn0.le hC').trans (by
      rw [show A = |x| + 1 + C from rfl, add_mul _ C]
      gcongr; exact le_mul_of_one_le_right hC.le hn1)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  calc
    _ = A ^ w * (A * n) ^ (-w) := by
          rw [Real.mul_rpow hA.le hn0.le, ← mul_assoc, ← Real.rpow_add hA,
            add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hn0.trans_le (le_max_left ..)) hhi (neg_nonpos.mpr hw))
      (Real.rpow_nonneg hA.le _)

private lemma one_add_le_irr {w : ℝ} (hw : 0 ≤ w)
    (h : (w : EReal) < mahlerExponent x 1) :
    1 + (w : EReal) ≤ irrationalityExponent x := by
  rw [← EReal.coe_one, ← EReal.coe_add]
  apply le_irrationalityExponent
  refine ⟨1, frequently_atTop.mpr fun B ↦ ?_⟩
  let A := (|x| + 1) * B + 1
  obtain ⟨f,⟨hd,hf⟩,hH,herr⟩ := exists_of_lt_ordinaryExponent h (mahler_levels x 1) A
  obtain ⟨n,m,hheight,he⟩ := trace_lin x f hd
  have hp : 0 < |n*x - m| := by
    rw [← he, abs_pos, ← Complex.ofReal_ne_zero, ofReal_aeval]
    exact hf
  rw [← ofReal_aeval, Complex.norm_real, Real.norm_eq_abs, he] at herr
  have h1 : 1 ≤ f.supNorm := one_le_supNorm (by rintro rfl; simp at hf)
  have hnB : (B : ℝ) < n := by
    rw [hheight] at hH
    simpa [A, mul_lt_mul_iff_right₀ (by positivity : 0 < |x| + 1)] using
      hH.trans_le (height_control n m zero_le_one (Nat.cast_nonneg n)
        (herr.le.trans (Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr hw))))
  have hn := (Nat.cast_nonneg B).trans_lt hnB
  refine ⟨n, by exact_mod_cast hnB.le, m, (error_iff hn).mpr ⟨hp,?_⟩⟩
  rw [one_mul]
  exact herr.trans_le (Real.rpow_le_rpow_of_nonpos hn
    (by rw [hheight]; exact le_max_left ..) (neg_nonpos.mpr hw))

lemma irrationalityExponent_eq_one_add (x : ℝ) :
    irrationalityExponent x = 1 + mahlerExponent x 1 := by
  apply le_antisymm
  · rw [irrationalityExponent_eq]
    refine iSup₂_le fun p hp ↦ ?_
    rcases le_total 1 p with hp' | hp'
    · obtain ⟨w,rfl,hw⟩ : ∃ w, p = 1 + w ∧ 0 ≤ w := ⟨p-1,by ring,by linarith⟩
      rw [EReal.coe_add, EReal.coe_one]
      gcongr; exact le_mahler_one hw hp
    · have h0 : (0 : EReal) ≤ mahlerExponent x 1 :=
        le_mahler_one (w := 0) le_rfl (by simpa using liouvilleWith_one x)
      exact le_trans (by exact_mod_cast hp' : (p : EReal) ≤ 1)
        (by simpa using add_le_add (le_refl (1 : EReal)) h0)
  · have eq {a b : EReal} : a ≤ b - 1 ↔ a + 1 ≤ b :=
      EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot 1)) (Or.inl (EReal.coe_ne_top 1))
    rw [add_comm, ← eq]
    by_contra! hlt
    obtain ⟨w,hw,h⟩ := EReal.exists_between_coe_real hlt
    have hw0 : 0 ≤ w := EReal.coe_nonneg.mp (le_trans (by
      rw [eq, zero_add]
      exact one_le_irrationalityExponent x) hw.le)
    apply hw.not_ge
    rw [eq, add_comm]
    exact one_add_le_irr hw0 h

/-! ## Dirichlet pigeonhole argument -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Operations
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quotient, dual and tensor gauges
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {v : P}

open Function (Surjective)

/-! ## Quotient -/

section

variable {p : V →ₗ[K] W} {g : V → ℝ}

theorem le_quotient (hp : Surjective p) {y : W} {c : ℝ}
    (h : ∀ x, p x = y → c ≤ g x) : c ≤ quotient g p y :=
  le_csInf (Set.Nonempty.image _ (hp y)) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

theorem le_mul_quotient (hp : Surjective p) {y : W} {c t : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, p x = y → t ≤ c * g x) : t ≤ c * quotient g p y := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨x, hx⟩ := hp y
    simpa using h x hx
  rw [← div_le_iff₀' hc]
  exact le_quotient hp (fun x hx => (div_le_iff₀' hc).mpr (h x hx))

theorem exists_lift_lt (hp : Surjective p) {y : W} {c : ℝ}
    (h : quotient g p y < c) : ∃ x, p x = y ∧ g x < c := by
  by_contra! hn
  exact h.not_ge (le_quotient hp hn)

namespace IsSeminorm

variable (hg : IsSeminorm v g)
include hg

theorem quotient_le (p : V →ₗ[K] W) (x) : _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.quotient g p (p x) ≤ g x :=
  csInf_le ⟨0, by rintro _ ⟨z, -, rfl⟩; exact hg.nonneg _⟩ ⟨x, rfl, rfl⟩

theorem quotient (hp : Surjective p) : IsSeminorm v (quotient g p) := by
  let q := Gauge.quotient g p
  have h0 (y) : 0 ≤ q y := le_quotient hp (fun _ _ => hg.nonneg _)
  show IsSeminorm v q
  refine ⟨h0, fun y z => ?_, fun a y => ?_, fun hv y z => ?_⟩
  · rw [← sub_le_iff_le_add]
    refine le_quotient hp ?_
    rintro x rfl
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_quotient hp ?_
    rintro w rfl
    rw [sub_le_iff_le_add', ← map_add]
    exact (hg.quotient_le p _).trans (hg.add_le ..)
  · have H (a : K) (y : W) : q (a • y) ≤ abv v a * q y := by
      apply le_mul_quotient hp ((abv v).nonneg _)
      rintro x rfl
      rw [← map_smul, ← hg.smul]
      exact hg.quotient_le ..
    apply le_antisymm (H ..)
    by_cases ha : a = 0
    · rw [ha, _root_.map_zero, zero_mul]; exact h0 _
    have h := H a⁻¹ (a • y)
    rw [inv_smul_smul₀ ha, map_inv₀, ← div_eq_inv_mul] at h
    exact (le_div_iff₀' ((abv v).pos ha)).mp h
  · by_contra h
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (lt_of_not_ge h)
    obtain ⟨x, rfl, hx⟩ := exists_lift_lt hp h₁
    obtain ⟨w, rfl, hw⟩ := exists_lift_lt hp h₂
    exact (lt_irrefl _) (((hg.quotient_le p (x + w)).trans (hg.nonarch hv _ _)).trans_lt
      (by rw [map_add]; exact max_lt hx hw))

end IsSeminorm

theorem IsGauge.quotient (hg : IsGauge v g) (hp : Surjective p) :
    IsGauge v (quotient g p) := by
  refine ⟨hg.toIsSeminorm.quotient hp, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp (f.comp p)
  refine ⟨exp c, fun y => le_mul_quotient hp (exp_pos _).le ?_⟩
  rintro x rfl
  exact hc x

theorem Good.quotient {g : P → V → ℝ} (hg : Good g) (hp : Surjective p) :
    Good (fun v => quotient (g v) p) := by
  refine ⟨fun v => (hg.seminorm v).quotient hp, fun y => ?_, fun f => ?_⟩
  · obtain ⟨x, rfl⟩ := hp y
    obtain ⟨E, hE, h⟩ := hg.upper x
    exact ⟨E, hE, fun v => ((hg.seminorm v).quotient_le p _).trans (h v)⟩
  · obtain ⟨E, hE, h⟩ := hg.lower (f.comp p)
    refine ⟨E, hE, fun v y => le_mul_quotient hp (exp_pos _).le ?_⟩
    rintro x rfl
    exact h v x

end

/-! ## Dual -/

/-! ## Tensor seminorm -/

/-! ## Contractions -/

/-! ## Descent to a tensor of quotients -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Exact
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cost and exact sequences

For induced gauges (restriction and quotient), the cost of the middle term
is at most the sum of costs, and conversely up to a dimension loss at infinity
(affecting only the archimedean places). The latter uses a pivot exchange argument.

Applications include the `Detect` lower bound and its stability under tensor product.

We also prove the cost formulas for tensor product, dual and copies.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

open Function (Exact Injective Surjective)

variable {U : Type*} [AddCommGroup U] [Module K U] {ι κ : Type*} {v : P}

section
variable {i : U →ₗ[K] V} {p : V →ₗ[K] W}

/-! ## Compatible determinants -/

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem exists_compatibleDet (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (b : Basis ι K U) (c : Basis κ K W) : ∃ d, CompatibleDet i p b c d := by
  obtain ⟨s, hs⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨e, rfl, rfl⟩ := hip.splitInjectiveEquiv hp ⟨s,hs⟩
  refine ⟨(b.prod c).map e.symm, fun x y => ?_⟩
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply,
    ← Matrix.det_fromBlocks_zero₂₁ _ (b.toMatrix (fun j => (e (y j)).1))]
  congr 1
  ext (j|j) (k|k) <;> simp [Basis.toMatrix_apply, Basis.map_repr]

/-! ## Upper bound -/

variable {b : Basis ι K U} {c : Basis κ K W} {d : Basis (ι ⊕ κ) K V} {g : V → ℝ}

/-! ## Lower bound -/

private theorem IsGauge.adapt (hg : IsGauge v g) (hi : Injective i) (b : Basis ι K U)
    (d e : Basis (ι ⊕ κ) K V) (s : Finset ι) :
    ∃ A : Basis (ι ⊕ κ) K V, (∀ j ∈ s, A (.inl j) ∈ Set.range i) ∧
      frameCost v g d A ≤ frameCost v g d e + s.card * arch v (log (finrank K V)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨e, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨A, hA, hc⟩ := ih
    let f : U →ₗ[K] (s → K) := LinearMap.pi fun k => (A.coord (.inl k)).comp i
    have := b.equivFun.symm.finiteDimensional
    have hf : LinearMap.ker f ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Module.finrank_pi, Fintype.card_coe, Module.finrank_eq_card_basis b]
      exact Finset.card_lt_univ_of_notMem hj
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
    obtain ⟨l, hl, a, ha, hca⟩ := hg.exists_exchange d A (x := i x) ((map_ne_zero_iff i hi).mpr hx0)
    refine ⟨a.reindex (Equiv.swap (.inl j) l), ?_, ?_⟩
    · intro k hk
      rw [Basis.reindex_apply, Equiv.symm_swap, ha]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [Equiv.swap_apply_left, Function.update_self]
        exact Set.mem_range_self _
      · have hkl : Sum.inl k ≠ l := by
          rintro rfl
          exact hl (congrFun (LinearMap.mem_ker.mp hx) ⟨k, hk⟩)
        have hkj : k ≠ j := fun he => hj (he ▸ hk)
        rw [Equiv.swap_apply_of_ne_of_ne (by simpa) hkl, Function.update_of_ne hkl]
        exact hA k hk
    · rw [frameCost_perm, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      linear_combination hc + hca

theorem IsGauge.le_logDet_exact (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hi : Injective i) (hp : Surjective p) :
    logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c
      ≤ logDet v g d + finrank K U * arch v (log (finrank K V)) := by
  rw [← sub_le_iff_le_add, Module.finrank_eq_card_basis b]
  refine le_logDet fun e => sub_le_iff_le_add.mpr ?_
  obtain ⟨A, hA, he⟩ := hg.adapt hi b d e Finset.univ
  rw [Finset.card_univ] at he
  apply le_trans _ he
  choose x hx using fun j => hA j (Finset.mem_univ j)
  let y := fun j => A (.inr j)
  have hd := h x y
  rw [show Sum.elim (i ∘ x) y = ⇑A from funext <| Sum.forall.mpr ⟨hx, fun _ => rfl⟩] at hd
  have hn := (d.isUnit_det A).ne_zero
  rw [hd, mul_ne_zero_iff] at hn
  obtain ⟨a, rfl⟩ := exists_basis_det b hn.1
  obtain ⟨a', ha⟩ := exists_basis_det c hn.2
  have hq := hg.quotient hp
  apply (add_le_add ((hg.comp hi).logDet_le_frameCost b a) (hq.logDet_le_frameCost c a')).trans
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    show log (Gauge.quotient g p (a' j)) ≤ log (g (A (.inr j))) from
      Real.log_le_log (hq.pos (a'.ne_zero j)) (by rw [ha]; exact hg.quotient_le p _))
  unfold frameCost
  rw [hd, ← ha, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne', Fintype.sum_sum_type]
  simp only [hx]
  linear_combination hs

end

/-! ## Global estimates -/

namespace Good

variable [Laws P] [FiniteDimensional K V] {i : U →ₗ[K] V} {p : V →ₗ[K] W}
variable {g : P → V → ℝ} (hg : Good g)
include hg

theorem le_cost_exact (hi : Injective i) (hp : Surjective p) (hip : Exact i p) :
    cost (fun v x => g v (i x)) + cost (fun v => Gauge.quotient (g v) p)
      ≤ cost g + finrank K U * log (finrank K V) := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  obtain ⟨d, hd⟩ := exists_compatibleDet hi hp hip (Module.finBasis K U) (Module.finBasis K W)
  exact (((hg.comp hi).hasMean_logDet _).add ((hg.quotient hp).hasMean_logDet _)).le
    ((hg.hasMean_logDet d).add ((hasMean_arch _).const_mul _))
    (fun v => (hg.isGauge v).le_logDet_exact hd hi hp)

theorem le_cost_submodule_quotient (S : Submodule K V) :
    cost (fun v (x : S) => g v x) + cost (fun v => Gauge.quotient (g v) S.mkQ)
      ≤ cost g + finrank K S * log (finrank K V) :=
  hg.le_cost_exact (i := S.subtype) (p := S.mkQ) S.subtype_injective S.mkQ_surjective
    (LinearMap.exact_subtype_mkQ S)

end Good

/-! ## Detection -/

/-! ## Tensor detection -/

/-! ## Tensor and related cost formulas -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Geometry_MinimaBasic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Successive minima: attainment
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Module (Basis finrank)
open scoped Classical

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {S : Set V} {h : V → ℝ}

lemma mem_lowSpan {x : V} {t : ℝ} (hm : x ∈ S) (hx : h x ≤ t) :
    x ∈ lowSpan K S h t :=
  Submodule.subset_span ⟨hm, hx⟩

lemma lowSpan_le {t : ℝ} {U : Submodule K V}
    (hU : ∀ x ∈ S, h x ≤ t → x ∈ U) :
    lowSpan K S h t ≤ U :=
  Submodule.span_le.mpr fun _ hx => hU _ hx.1 hx.2

lemma lowSpan_mono : Monotone (lowSpan K S h) :=
  fun _ _ h => lowSpan_le fun _ hx hy => mem_lowSpan hx (hy.trans h)

namespace DiscreteCost

variable (d : DiscreteCost K S h)
include d

lemma exists_min {T : Set V} (hs : T ⊆ S) (hT : T.Nonempty) :
    ∃ x ∈ T, ∀ y ∈ T, h x ≤ h y := by
  obtain ⟨z, hz⟩ := hT
  have hf : (h '' {x ∈ T | h x ≤ h z}).Finite :=
    (d.finite (h z)).subset (Set.image_mono fun x hx => ⟨hs hx.1, hx.2⟩)
  obtain ⟨t, ⟨x, ⟨hx, hxz⟩, rfl⟩, hmin⟩ :=
    Set.exists_min_image _ id hf ⟨_, z, ⟨hz, le_rfl⟩, rfl⟩
  refine ⟨x, hx, fun y hy => ?_⟩
  rcases le_total (h y) (h z) with hyz | hyz
  · exact hmin (h y) ⟨y, ⟨hy, hyz⟩, rfl⟩
  · exact hxz.trans hyz

variable [FiniteDimensional K V]

private lemma greedy {n : ℕ} (hn : n ≤ finrank K V) :
    ∃ b : Fin n → V, LinearIndependent K b ∧
      ∀ i, b i ∈ S ∧
        IsLeast {t | i.val < finrank K (lowSpan K S h t)} (h (b i)) ∧
        ∀ x ∈ S, x ∉ Submodule.span K (Set.range b) → h (b i) ≤ h x := by
  induction n with
  | zero => exact ⟨0, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b, hb, gb⟩ := ih (Nat.le_of_succ_le hn)
    let U := Submodule.span K (Set.range b)
    have hd : finrank K U = n := (finrank_span_eq_card hb).trans (Fintype.card_fin _)
    have : (S \ U).Nonempty := by
      apply Set.sdiff_nonempty.mpr
      intro hs
      have le := Submodule.span_le.mpr hs
      have q := Submodule.finrank_mono le
      rw [d.span, finrank_top, hd] at q
      exact (not_lt_of_ge q) hn
    obtain ⟨x, ⟨xs, xu⟩, hx⟩ := d.exists_min Set.sdiff_subset this
    have hli := linearIndependent_finSnoc.mpr ⟨hb, xu⟩
    let V' := Submodule.span K (Set.range (Fin.snoc b x))
    have sub : U ≤ V' := Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, Fin.snoc_castSucc ..⟩)
    refine ⟨_, hli, ?_⟩
    refine Fin.lastCases ?_ ?_
    · rw [Fin.snoc_last]
      refine ⟨xs, ⟨?_, ?_⟩, fun y ys yu => hx y ⟨ys, fun h => yu (sub h)⟩⟩
      · have le : V' ≤ lowSpan K S h (h x) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨i, rfl⟩
          induction i using Fin.lastCases with
          | last =>
            rw [Fin.snoc_last]
            exact mem_lowSpan xs le_rfl
          | cast i =>
            rw [Fin.snoc_castSucc]
            exact mem_lowSpan (gb i).1 ((gb i).2.2 x xs xu)
        exact (show n.succ = _ from ((finrank_span_eq_card hli).trans
          (Fintype.card_fin _)).symm).le.trans (Submodule.finrank_mono le)
      · intro t ht
        by_contra! htx
        have le : lowSpan K S h t ≤ U := lowSpan_le fun y ys hy =>
          by_contra fun yu => (not_le_of_gt htx) ((hx y ⟨ys, yu⟩).trans hy)
        exact (not_lt_of_ge ((Submodule.finrank_mono le).trans hd.le)) ht
    · intro i
      rw [Fin.snoc_castSucc]
      exact ⟨(gb i).1, (gb i).2.1, fun y ys yu => (gb i).2.2 y ys (fun h => yu (sub h))⟩

/-- The minima are attained as the costs of a basis in `S`. -/
theorem exists_basis {n : ℕ} (hn : finrank K V = n) :
    ∃ b : Basis (Fin n) K V,
      (∀ i, b i ∈ S) ∧ ∀ i, h (b i) = minimum K S h i := by
  subst n
  obtain ⟨b, hb, gb⟩ := d.greedy le_rfl
  refine ⟨Basis.mk hb
    (hb.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge, ?_⟩
  rw [Basis.coe_mk]
  exact ⟨fun i => (gb i).1, fun i => (gb i).2.1.csInf_eq.symm⟩

lemma minimum_le_iff {i : ℕ} (hi : i < finrank K V) {t : ℝ} :
    minimum K S h i ≤ t ↔ i < finrank K (lowSpan K S h t) := by
  obtain ⟨b, _, gb⟩ := d.greedy le_rfl
  have hl := (gb ⟨i, hi⟩).2.1
  rw [show minimum K S h i = _ from hl.csInf_eq]
  exact ⟨fun ht => lt_of_lt_of_le hl.1 (Submodule.finrank_mono (lowSpan_mono ht)),
    fun ht => hl.2 ht⟩

lemma lt_finrank (i : ℕ) (hi : i < finrank K V) :
    i < finrank K (lowSpan K S h (minimum K S h i)) :=
  (d.minimum_le_iff hi).mp le_rfl

lemma minimum_le {i : ℕ} {t : ℝ} (ht : i < finrank K (lowSpan K S h t)) :
    minimum K S h i ≤ t :=
  (d.minimum_le_iff (ht.trans_le (Submodule.finrank_le _))).mpr ht

lemma range_filter (t : ℝ) :
    (Finset.range (finrank K V)).filter (fun i => minimum K S h i ≤ t) =
      Finset.range (finrank K (lowSpan K S h t)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hi, ht⟩ => (d.minimum_le_iff hi).mp ht,
    fun ht => ⟨ht.trans_le (Submodule.finrank_le _), d.minimum_le ht⟩⟩

/-- Span of low vectors in a minimum basis. -/
theorem lowSpan_eq {n : ℕ} (b : Basis (Fin n) K V) (hb : ∀ i, b i ∈ S)
    (hc : ∀ i, h (b i) = minimum K S h i) (t : ℝ) :
    lowSpan K S h t = Submodule.span K
      (b '' {i : Fin n | minimum K S h i ≤ t}) := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact mem_lowSpan (hb i) ((hc i).trans_le hi)
  have hn := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have hle := (lowSpan K S h t).finrank_le.trans_eq hn
  have : {i : Fin n | minimum K S h i ≤ t} = Set.range (Fin.castLE hle) := by
    rw [Fin.range_castLE]
    exact Set.ext fun i => d.minimum_le_iff (hn.symm ▸ i.isLt)
  rw [this, ← Set.range_comp, finrank_span_eq_card
    (b.linearIndependent.comp _ (Fin.castLE_injective hle)), Fintype.card_fin]

/-- Compare two costs via inclusion on low spans at a single price. -/
theorem minimum_compare
    {T : Set V} {k : V → ℝ} (d' : DiscreteCost K T k)
    {i : ℕ} (hi : i < finrank K V) {t : ℝ}
    (hsub : lowSpan K T k (minimum K T k i) ≤ lowSpan K S h t) :
    minimum K S h i ≤ t :=
  d.minimum_le ((d'.lt_finrank i hi).trans_le (Submodule.finrank_mono hsub))

lemma minimum_le_add
    {k : V → ℝ} (d' : DiscreteCost K S k) {C : ℝ}
    (hC : ∀ x ∈ S, x ≠ 0 → h x ≤ k x + C)
    {i : ℕ} (hi : i < finrank K V) :
    minimum K S h i ≤ minimum K S k i + C := by
  refine d.minimum_compare d' hi (lowSpan_le fun x hx ht => ?_)
  by_cases hz : x = 0
  · exact hz.symm ▸ Submodule.zero_mem _
  exact mem_lowSpan hx ((hC x hx hz).trans (by gcongr))

lemma exists_eq {i : ℕ} (hi : i < finrank K V) :
    ∃ x ∈ S, x ≠ 0 ∧ h x = minimum K S h i := by
  obtain ⟨b, hb, hc⟩ := d.exists_basis rfl
  exact ⟨b ⟨i, hi⟩, hb _, b.ne_zero _, hc _⟩

lemma minimum_zero_le {x : V} (hx : x ∈ S) (hne : x ≠ 0) :
    minimum K S h 0 ≤ h x := by
  apply d.minimum_le
  refine Submodule.one_le_finrank_iff.mpr (fun he => hne ?_)
  have hx' : x ∈ lowSpan K S h (h x) := mem_lowSpan hx le_rfl
  simpa [he] using hx'

end DiscreteCost
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Geometry_Count
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
open Module (Basis finrank)
open scoped Classical

open Function

universe u

namespace Parity

variable {V : Type u} [AddCommGroup V]

theorem Bound.ncard_le {B : Set V} {r} (h : Bound B r) {s : Set V} (hs : s.Finite)
    (hB : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ B) : s.ncard ≤ r := by
  let := hs.fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact h _ _ Subtype.val_injective fun x y => hB x x.prop y y.prop

theorem Bound.mono {B : Set V} {r s : ℝ} (h : Bound B r) (hrs : r ≤ s) : Bound B s :=
  fun _ _ f hf hB => (h _ f hf hB).trans hrs

variable [Module.IsTorsionFree ℤ V]

theorem Bound.split {B B' : Set V} (hB : B.Finite)
    (hstep : ∀ x ∈ Submodule.span ℤ B, x + x ∈ B → x ∈ B')
    {r : ℝ} (h : Bound B' r) :
    Bound B (2 ^ finrank ℤ (Submodule.span ℤ B) * r) := by
  let M := Submodule.span ℤ B
  have : Module.Finite ℤ M := Module.Finite.span_of_finite ℤ hB
  have : Module.Free ℤ M := by infer_instance
  let := Fintype.ofFinite (ModN M 2)
  intro X _ f hf hd
  -- choose a center-or-zero
  have : ∃ v, ∀ x, f x - v ∈ B := by
    cases isEmpty_or_nonempty X
    · exact ⟨0, isEmptyElim⟩
    · exact ⟨f Classical.ofNonempty, fun x => hd x _⟩
  obtain ⟨v, hv⟩ := this
  let g (x) : M := ⟨_, Submodule.subset_span (hv x)⟩
  let color (x) := ModN.mkQ 2 (g x)
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv color), Fintype.card_sigma, Nat.cast_sum]
  have he : ∑ _c : ModN M 2, r = 2 ^ finrank ℤ M * r := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      ModN.natCard_eq]; norm_cast
  refine le_trans (Finset.sum_le_sum (fun c _ => ?_)) he.le
  obtain ⟨d, rfl⟩ := (show Function.Surjective (ModN.mkQ (G := ↥M) 2) from
    Submodule.mkQ_surjective _) c
  let Y := {x // color x = ModN.mkQ 2 d}
  have lift (x : Y) : ∃ z : M, (z : V) + z = f x - v - d := by
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).mp x.prop
    have hz' : z + z = g x - d := by simpa [two_smul] using hz
    exact ⟨z, congrArg Subtype.val hz'⟩
  choose z hz using lift
  have e (x y : Y) : (z x : V) - z y + ((z x : V) - z y) = f x - f y := by
    rw [sub_add_sub_comm, hz, hz]; abel
  refine h _ (fun x => z x) ?_ (fun x y =>
    hstep _ (M.sub_mem (z x).prop (z y).prop) (by rw [e]; exact hd _ _))
  intro x y hxy
  beta_reduce at hxy
  exact Subtype.ext (hf (sub_eq_zero.mp (by rw [← e, hxy, sub_self, add_zero])))

theorem bound_zero {B : Set V} (hB : B.Finite) (h : finrank ℤ (Submodule.span ℤ B) = 0) :
    Bound B 1 := by
  have := Module.Finite.span_of_finite ℤ hB
  rw [Submodule.finrank_eq_zero] at h
  intro X _ f hf hd
  have : Subsingleton X := ⟨fun x y => by
    have he : f x - f y ∈ Submodule.span ℤ B := Submodule.subset_span (hd x y)
    rw [h] at he
    exact hf (sub_eq_zero.mp he)⟩
  exact_mod_cast Fintype.card_le_one_iff_subsingleton.mpr this

variable {ι : Type*}

private theorem prod_max (s : Finset ι) (q : ι → ℝ) :
    2 ^ (s.filter (fun i => 1 ≤ q i)).card * ∏ i ∈ s, max 1 (q i) ≤
      ∏ i ∈ s, max 1 (2 * q i) := by
  rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ => by split <;> positivity) (fun i _ => ?_)
  split
  next h => rw [max_eq_right h]; exact le_max_right ..
  next h => rw [max_eq_left (le_of_not_ge h), one_mul]; exact le_max_left ..

/-- Iterated splitting. Think `q t i` = radius at scale t / i-th successive
minimum. The scales can be logarithmic, etc. -/
theorem count {T : Type*} (s : Finset ι) (d : ℕ)
    (B : T → Set V) (q : T → ι → ℝ) (half : T → T)
    (hq : ∀ t i, 2 * q (half t) i = q t i)
    (hB : ∀ t, (B t).Finite)
    (hstep : ∀ t, ∀ x ∈ Submodule.span ℤ (B t), x + x ∈ B t → x ∈ B (half t))
    (hd : ∀ t, finrank ℤ (Submodule.span ℤ (B t)) ≤
      (s.filter (fun i => 1 ≤ q t i)).card * d)
    (t : T) :
    Bound (B t) ((∏ i ∈ s, max 1 (2 * q t i)) ^ d) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i ∈ s, q t i < 2 ^ n := by
    obtain ⟨b, hb⟩ := (s.finite_toSet.image (q t)).bddAbove
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ) < 2)
    exact ⟨n, fun i hi => (hb ⟨i, hi, rfl⟩).trans_lt hn⟩
  induction n generalizing t with
  | zero =>
    simp only [pow_zero] at hn
    have h := hd t
    rw [Finset.filter_false_of_mem (fun i hi => (hn i hi).not_ge), Finset.card_empty, zero_mul] at h
    exact (bound_zero (hB t) (Nat.eq_zero_of_le_zero h)).mono
      (one_le_pow₀ (Finset.one_le_prod (fun _ _ => le_max_left ..)))
  | succ n ih =>
    specialize ih (half t) (fun i hi => by
      have h := hn i hi
      rw [← hq, pow_succ] at h
      linarith)
    simp_rw [hq] at ih
    refine (ih.split (hB t) (hstep t)).mono ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hd t))
      (pow_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)) _)).trans ?_
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity)
      (Finset.prod_nonneg (fun _ _ => by positivity))) (prod_max ..) _

end Parity

/-- Independent choice in basis directions. -/
theorem prod_le_card_of_basis {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    {S : Set V} (hS : S.Finite) (b : Basis ι K V) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (u : ι → Finset K) (hu : ∀ i, q i ≤ (u i).card)
    (h : ∀ a : ι → K, (∀ i, a i ∈ u i) → (∑ i, a i • b i) ∈ S) :
    ∏ i, q i ≤ S.ncard := by
  refine (Finset.prod_le_prod (fun i _ => hq i) (fun i _ => hu i)).trans ?_
  rw [← Nat.cast_prod, Nat.cast_le, ← Fintype.card_piFinset, Set.ncard_eq_toFinset_card S hS]
  exact Finset.card_le_card_of_injOn b.equivFun.symm
    (fun a ha => hS.mem_toFinset.mpr (by
      rw [Basis.equivFun_symm_apply]; exact h a (Fintype.mem_piFinset.mp ha)))
    b.equivFun.symm.injective.injOn

/-! ## Lattice counts -/

/-! ## Coordinate case -/

open MeasureTheory Fintype

/-! ## Mahler compactness -/

open Matrix

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Approx
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fin_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.inf_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qFinPlace_resPrime _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Approximation, fractional ideals and completions

* Weak and strong (all finite places) approximation.
* Finite-place value groups in the completions.
* Fractional ideals via their box radii: membership, factorization,
  absolute norm.
* Maps on completions and relative degrees.
-/

section
noncomputable section


open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

private lemma denseRange_finite [Finite ι] {v : ι → Place K} (hv : Injective v) :
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  have h := AbsoluteValue.denseRange_algebraMap_pi (fun i => (v i).isNontrivial)
    (fun _ _ hij he => hij (hv ((isEquiv_iff_eq _ _).mp he)))
  let f (i) := (algebraMap K (v i).Completion).comp (WithAbs.equiv (v i).abv).toRingHom
  have hc i : Continuous (f i) :=
    ((v i).isometry_comp_withAbs _ (v i).norm_algebraMap).continuous
  have hd i : DenseRange (f i) := by
    apply (v i).denseRange_algebraMap.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨WithAbs.toAbs _ x, rfl⟩
  exact (DenseRange.piMap hd).comp h (.piMap hc)

lemma denseRange_algebraMap_pi {v : ι → Place K} (hv : Injective v) :
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  intro y
  rw [mem_closure_iff]
  intro s hs hy
  obtain ⟨I,u,h,hle⟩ := isOpen_pi_iff.mp hs y hy
  have ho : IsOpen (Set.univ.pi fun i : I => u i) :=
    isOpen_set_pi Set.finite_univ (fun i _ => (h i i.property).1)
  obtain ⟨x,hx⟩ := (denseRange_finite (v := fun i : I => v i)
    (hv.comp Subtype.val_injective)).exists_mem_open ho
    ⟨fun i => y i, fun i _ => (h i i.property).2⟩
  exact ⟨_, hle (fun i hi => hx (i := ⟨i,hi⟩) trivial), x, rfl⟩

lemma weak_approx {v : ι → Place K} (hv : Injective v) {s : Set ι} (hs : s.Finite)
    (a : (i : ι) → (v i).Completion) {ε : ι → ℝ} (hε : ∀ i ∈ s, 0 < ε i) :
    ∃ x : K, ∀ i ∈ s, ‖algebraMap K _ x - a i‖ < ε i := by
  have ho : IsOpen (s.pi fun i => Metric.ball (a i) (ε i)) :=
    isOpen_set_pi hs (fun _ _ => Metric.isOpen_ball)
  obtain ⟨x,hx⟩ := (denseRange_algebraMap_pi hv).exists_mem_open ho
    ⟨a, fun i hi => Metric.mem_ball_self (hε i hi)⟩
  refine ⟨x, fun i hi => ?_⟩
  rw [← dist_eq_norm]
  exact hx i hi

end Place

namespace FinPlace

lemma exists_small_step (v : FinPlace K) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, v.step ^ (-(n:ℤ)) < r := by
  simp_rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ v.one_lt_step)

lemma crt {s : Set (FinPlace K)} (hs : s.Finite)
    (a : FinPlace K → 𝓞 K) {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ b : 𝓞 K, ∀ v ∈ s, v.abv ((b:K) - a v) < ε v := by
  choose! n hn using (fun v hv => exists_small_step v (hε v hv))
  obtain ⟨b,hb⟩ := exists_forall_sub_mem_ideal (s := hs.toFinset)
    (fun v => v.asIdeal) n (fun v _ => v.prime)
    (fun _ _ _ _ h e => h (HeightOneSpectrum.ext e)) (fun v => a v)
  refine ⟨b, fun v hv => ?_⟩
  exact ((v.mem_pow_iff _ _).mp (hb v (hs.mem_toFinset.mpr hv))).trans_lt (hn v hv)

lemma integral_cutoff {s : Set (FinPlace K)} (hs : s.Finite)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ b : 𝓞 K, (∀ v ∈ s, v.abv ((b:K) - 1) < ε v) ∧
      ∀ v ∉ s, v.abv (b:K) ≤ R v := by
  let e v := if v ∈ s then ε v else R v
  obtain ⟨b,hb⟩ := crt (hs.union (eventually_cofinite.mp hR'))
    (fun v => if v ∈ s then 1 else 0) (ε := e)
    (by intro v _; dsimp [e]; split; exact hε v ‹_›; exact hR v)
  refine ⟨b, fun v hv => ?_, fun v hv => ?_⟩
  · simpa [e, hv] using hb v (Or.inl hv)
  · by_cases h : 1 ≤ R v
    · exact (v.abv_le_one b).trans h
    simpa [e, hv] using (hb v (Or.inr h)).le

/-- Approximate at every finite place. The targets are integral and the radii
are at least one at all but finitely many places. -/
lemma strong_approx (a : (v : FinPlace K) → v.place.Completion)
    (ha : ∀ᶠ v in cofinite, ‖a v‖ ≤ 1)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ x : K, ∀ v, ‖algebraMap K _ x - a v‖ ≤ R v := by
  let s := {v | ¬(‖a v‖ ≤ 1 ∧ 1 ≤ R v)}
  have hs : s.Finite := eventually_cofinite.mp (ha.and hR')
  obtain ⟨x,hx⟩ := Place.weak_approx (v := fun v => v.place)
    (fun _ _ => Place.fin.inj) hs a (ε := R) (fun v _ => hR v)
  let d v := R v / max 1 (v.abv x)
  have hd (v) : 0 < d v := div_pos (hR v) (zero_lt_one.trans_le (le_max_left _ _))
  have hd' : ∀ᶠ v in cofinite, 1 ≤ d v := by
    filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_le_one x), hR'] with v hv hv'
    simpa [d, max_eq_left (show v.abv x ≤ 1 from hv)]
  obtain ⟨b,hb,hb'⟩ := integral_cutoff hs (ε := d) (fun v _ => hd v) hd hd'
  refine ⟨b * x, fun v => ?_⟩
  have h {y} (hy : v.abv y ≤ d v) :
      ‖algebraMap K v.place.Completion (y*x)‖ ≤ R v := by
    rw [Place.norm_algebraMap, map_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) (v.abv.nonneg _)).trans
      ((le_div_iff₀ (zero_lt_one.trans_le (le_max_left _ _))).mp hy)
  by_cases hv : v ∈ s
  · rw [show (b:K)*x = ((b:K)-1)*x+x by ring, map_add, add_sub_assoc]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb v hv).le) (hx v hv).le)
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb' v hv)) ?_)
    simp only [s, Set.mem_ofPred_eq, not_not] at hv
    rw [norm_neg]
    exact hv.1.trans hv.2

end FinPlace

/-! ### Fractional ideals and radii -/

open FractionalIdeal

variable {I J : FracIdeal K}

namespace FinPlace

variable (v : FinPlace K)

lemma radius_eq (hI : I ≠ 0) : v.radius I = v.step ^ (- count K v I) :=
  ite_eq_right hI

lemma radius_pos (hI : I ≠ 0) : 0 < v.radius I := by
  rw [radius_eq v hI]
  exact zpow_pos v.step_pos _

lemma radius_nonneg (I : FracIdeal K) : 0 ≤ v.radius I := by
  rcases eq_or_ne I 0 with rfl | h
  · simp
  exact (v.radius_pos h).le

lemma radius_mono : Monotone v.radius := by
  intro I J h
  rcases eq_or_ne I 0 with rfl | hI
  · rw [map_zero]
    exact v.radius_nonneg J
  have hJ : J ≠ 0 := by
    rintro rfl
    exact hI (h.antisymm I.zero_le)
  rw [radius_eq v hI, radius_eq v hJ, zpow_le_zpow_iff_right₀ v.one_lt_step, neg_le_neg_iff]
  exact count_mono K v hI h

lemma radius_span_algebraMap (z : 𝓞 K) :
    v.radius (spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K z)) = v.abv (algebraMap (𝓞 K) K z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : algebraMap (𝓞 K) K z ≠ 0 := by simpa
  rw [radius_eq v (spanSingleton_ne_zero_iff.mpr hz'), ← coeIdeal_span_singleton,
    count_coe K v (by simpa), abv_eq_val, HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_if_neg hz, valToReal_exp]

@[simp] lemma radius_span (x : K) :
    v.radius (spanSingleton (𝓞 K)⁰ x) = v.abv x := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb' : algebraMap (𝓞 K) K b ≠ 0 := by simpa using hb
  rw [div_eq_iff hb'] at e
  apply mul_right_cancel₀ (v.abv.pos hb').ne'
  rw [← map_mul v.abv, ← radius_span_algebraMap v b, ← map_mul,
    spanSingleton_mul_spanSingleton, ← e, radius_span_algebraMap]

lemma abv_le_radius {x : K} (hx : x ∈ I) : v.abv x ≤ v.radius I := by
  rw [← radius_span]
  exact v.radius_mono (spanSingleton_le_iff_mem.mpr hx)

lemma le_iff_radius_le : I ≤ J ↔ ∀ v : FinPlace K, v.radius I ≤ v.radius J := by
  refine ⟨fun h v => v.radius_mono h, fun h => ?_⟩
  rcases eq_or_ne I 0 with rfl | hI
  · exact J.zero_le
  have hJ : J ≠ 0 := by
    rintro rfl
    let w : FinPlace K := (Classical.ofNonempty : PPlace K 2).val
    exact (w.radius_pos hI).not_ge (by simpa using h w)
  suffices hle : I * J⁻¹ ≤ 1 by
    simpa [mul_assoc, inv_mul_cancel₀ hJ] using mul_le_mul_of_nonneg_right hle J.zero_le
  intro x hx
  have hi : IsIntegral ℤ x := (isIntegral_iff x).mpr (fun v => (v.abv_le_radius hx).trans (by
    rw [map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one (v.radius_pos hJ)]
    exact h v))
  exact (mem_one_iff _).mpr ⟨⟨x,hi⟩,rfl⟩

lemma mem_iff_le_radius {x : K} : x ∈ I ↔ ∀ v : FinPlace K, v.abv x ≤ v.radius I := by
  rw [← spanSingleton_le_iff_mem, le_iff_radius_le]
  simp

lemma absNorm_eq_finprod (hI : I ≠ 0) :
    (absNorm I : ℝ) = ∏ᶠ w : FinPlace K, (w.radius I)⁻¹ ^ w.deg := by
  let f (w : FinPlace K) := (w.asIdeal : FracIdeal K) ^ count K w I
  have hf : HasFiniteMulSupport f := by
    apply (eventually_cofinite (p := fun w => f w = 1)).mp
    filter_upwards [finite_factors I] with w hw
    simp [f,hw]
  have h : ∏ᶠ w, f w = I := finprod_heightOneSpectrum_factorization' K hI
  let g : FracIdeal K →*₀ ℝ := (Rat.castHom ℝ).toMonoidWithZeroHom.comp absNorm
  change g I = _
  conv => lhs; rw [← h, map_finprod g hf]
  refine finprod_congr fun w => ?_
  change (absNorm ((w.asIdeal : FracIdeal K) ^ count K w I) : ℝ) = _
  rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast, ← w.step_pow_deg,
    radius_eq w hI, zpow_neg, inv_inv, ← zpow_natCast, ← zpow_mul, mul_comm _ (count ..),
    zpow_mul, zpow_natCast]

lemma log_absNorm (hI : I ≠ 0) :
    Real.log (absNorm I) = ∑ᶠ w : FinPlace K, -(w.deg * Real.log (w.radius I)) := by
  rw [absNorm_eq_finprod hI,
    Real.log_finprod (fun w => pow_pos (inv_pos.mpr (w.radius_pos hI)) _)]
  exact finsum_congr (fun _ => by rw [Real.log_pow, Real.log_inv, mul_neg])

lemma le_floorLog_iff (r : ℝ) (n : ℤ) :
    n ≤ v.floorLog r ↔ v.step ^ n ≤ Real.exp r := by
  rw [floorLog, Int.le_floor, le_div_iff₀ (Real.log_pos v.one_lt_step),
    ← Real.log_le_iff_le_exp (zpow_pos v.step_pos _), Real.log_zpow]

lemma step_floorLog_le (r : ℝ) : v.step ^ (v.floorLog r) ≤ Real.exp r :=
  (v.le_floorLog_iff ..).mp le_rfl

lemma le_step_floorLog_iff (r : ℝ) (x : K) :
    v.abv x ≤ v.step ^ (v.floorLog r) ↔ v.abv x ≤ Real.exp r := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.exp_nonneg, (zpow_pos v.step_pos (v.floorLog r)).le]
  rw [v.abv_eq_step hx, zpow_le_zpow_iff_right₀ v.one_lt_step, le_floorLog_iff]

lemma step_floorLog_eq {r : ℝ} (h : ∃ x, v.abv x = Real.exp r) :
    v.step ^ (v.floorLog r) = Real.exp r := by
  obtain ⟨x,hx⟩ := h
  exact (v.step_floorLog_le r).antisymm (hx.ge.trans ((v.le_step_floorLog_iff r x).mpr hx.le))

lemma idealOfBox_ne_zero (R : FinPlace K → ℝ) : idealOfBox R ≠ 0 :=
  finprod_ne_zero (fun w => zpow_ne_zero _ (coeIdeal_ne_zero.mpr w.ne_bot))

variable {R : FinPlace K → ℝ}

lemma count_idealOfBox (hR : HasFiniteSupport R) :
    count K v (idealOfBox R) = - v.floorLog (R v) := by
  refine count_finprod K v (fun w : FinPlace K => - w.floorLog (R w)) ?_
  have h : ∀ᶠ w in cofinite, R w = 0 := eventually_cofinite.mpr hR
  filter_upwards [h] with w hw using (by rw [hw, floorLog_zero, neg_zero])

lemma radius_idealOfBox (hR : HasFiniteSupport R) :
    v.radius (idealOfBox R) = v.step ^ v.floorLog (R v) := by
  rw [radius_eq v (idealOfBox_ne_zero R), count_idealOfBox v hR, neg_neg]

lemma mem_idealOfBox (hR : HasFiniteSupport R) (x : K) :
    x ∈ idealOfBox R ↔ ∀ v : FinPlace K, v.abv x ≤ Real.exp (R v) := by
  simp_rw [mem_iff_le_radius, radius_idealOfBox _ hR, le_step_floorLog_iff]

lemma exists_fracIdeal (hR : HasFiniteSupport R)
    (hex : ∀ w : FinPlace K, ∃ x, w.abv x = Real.exp (R w)) :
    ∃ I : (FracIdeal K)ˣ,
      (∀ x ∈ I.val, ∀ w : FinPlace K, w.abv x ≤ Real.exp (R w)) ∧
      Real.log (absNorm I.val) = ∑ᶠ w : FinPlace K, -(w.deg * R w) := by
  refine ⟨Units.mk0 (idealOfBox R) (idealOfBox_ne_zero R), fun x => (mem_idealOfBox hR x).mp, ?_⟩
  change Real.log (absNorm (idealOfBox R)) = _
  rw [log_absNorm (idealOfBox_ne_zero R)]
  refine finsum_congr fun w => ?_
  rw [radius_idealOfBox w hR, w.step_floorLog_eq (hex w), Real.log_exp]

end FinPlace

/-! ### Maps on completions -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Minkowski
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fin_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.inf_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qFinPlace_resPrime _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Minkowski bounds over a number field

We work directly over the field (the target centers in the field itself).
A log-radius will be assumed exact at finite places, not falling strictly
between two values. The homogeneous problem is Minkowski's theorem on a
convex body in a fractional ideal. Multiplying one such small element by
a bounded basis gives the inhomogeneous and counting versions.

For an adelic gauge, we deduce the following (the assembly node `MinkowskiLaws`):
* A representative of each line with good control at every place, and discreteness
  of costs.
* Asymptotic lower bound for counts in terms of the cost: induct by quotienting
  by a line. This uses inhomogeneous scalar counting in fibers. It avoids any
  calculation of a high-rank adelic volume.
* Upper bound by successive minima by parity splitting (as in real GoN).
* Lower bound by successive minima by combining independent vectors.
* Sum of minima estimate by comparing the asymptotic counts.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical

open Filter NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem finrank_pos : (0 : ℝ) < finrank ℚ K :=
  Nat.cast_pos.mpr Module.finrank_pos

theorem finrank_mul_mean {R : Place K → ℝ} (hR : Light R) :
    finrank ℚ K * mean R = (∑ w : InfinitePlace K, w.mult * R (.inf w)) +
      ∑ᶠ w : FinPlace K, w.deg * R (.fin w) := by
  have : finrank ℚ K * mean R = ∑ᶠ v : Place K, v.deg * R v := by
    rw [mean_place, mul_finsum]
    refine finsum_congr fun v => ?_
    rw [Place.weight, ← mul_assoc, mul_div_cancel₀ _ finrank_pos.ne']
  exact this.trans (Place.finsum_split (hR.hasFiniteSupport.mul_right _))

open mixedEmbedding MeasureTheory
open scoped NNReal ENNReal

private theorem minkowskiBound_le (I : (FracIdeal K)ˣ) :
    (minkowskiBound K I).toReal ≤
      exp (log (FractionalIdeal.absNorm I.val) +
        |log (discr K)| + finrank ℚ K) := by
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)),
    exp_add, exp_add, mixedEmbedding.finrank]
  refine mul_le_mul (mul_le_mul (le_exp_log _) ?_ (by positivity) (by positivity))
    ?_ (by positivity) (by positivity)
  · refine (mul_le_of_le_one_left (sqrt_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
    refine (le_exp_log _).trans (exp_le_exp.mpr ?_)
    rw [log_sqrt (abs_nonneg _), log_abs]
    linarith [le_abs_self (log (discr K)), abs_nonneg (log (discr K))]
  · rw [← mul_one (finrank ℚ K : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1:ℝ)]) _

private theorem exp_le_volume (f : InfinitePlace K → ℝ) :
    exp (∑ w, w.mult * f w) ≤
      (volume (convexBodyLT K fun w => (exp (f w)).toNNReal)).toReal := by
  rw [convexBodyLT_volume, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    NNReal.coe_prod]
  simp_rw [NNReal.coe_pow, Real.coe_toNNReal _ (exp_pos _).le, exp_sum, exp_nat_mul]
  exact le_mul_of_one_le_left (by positivity) (one_le_convexBodyLTFactor _)

theorem exists_small_scalar {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (hm : |log (discr K)| / finrank ℚ K + 1 < mean R) :
    ∃ a : K, a ≠ 0 ∧ ∀ v, v.abv a ≤ exp (R v) := by
  obtain ⟨I, hI, hlog⟩ := FinPlace.exists_fracIdeal (R := fun v => R (.fin v))
    (Place.eventually_iff_fin.mp hR.eventually)
    (fun v => hf (.fin v) (by simp))
  have h : (minkowskiBound K I).toReal <
      (volume (convexBodyLT K fun w => (exp (R (.inf w))).toNNReal)).toReal := by
    refine lt_of_lt_of_le ?_ (exp_le_volume (fun w => R (.inf w)))
    refine (minkowskiBound_le I).trans_lt (exp_lt_exp.mpr ?_)
    rw [hlog, finsum_neg_distrib]
    have hpos := finrank_pos (K := K)
    linear_combination ↑(finrank ℚ K) * hm + finrank_mul_mean hR -
      mul_div_cancel₀ |log (discr K)| hpos.ne'
  obtain ⟨x, hx, hx0, hx'⟩ := exists_ne_zero_mem_ideal_lt K I
    (lt_of_not_ge (fun he => h.not_ge (ENNReal.toReal_mono (minkowskiBound_lt_top K I).ne he)))
  refine ⟨x, hx0, ?_⟩
  rintro (w | w)
  · exact le_trans (hx' w).le (Real.coe_toNNReal _ (exp_pos _).le).le
  · exact hI x hx w

variable (K) in
theorem exists_basis_spanLoss :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, (∀ i, IsIntegral ℤ (b i)) ∧
      ∀ w : InfinitePlace K, (∑ i, w (b i)) ≤ exp (spanLoss K + 1) := by
  have h := lt_add_one (spanLoss K)
  rw [spanLoss] at h
  refine Exists.elim (exists_lt_of_csInf_lt ?_ ((max_lt_iff.mp h).2))
    (fun t ⟨⟨_, b, hb, h'⟩, ht⟩ => ⟨b, hb, fun w => (h' w).trans (exp_le_exp.mpr ht.le)⟩)
  let e := (integralBasis K).indexEquiv (Module.finBasis ℚ K)
  let b := (integralBasis K).reindex e
  obtain ⟨c, hc⟩ := exists_exp_upper (fun w : InfinitePlace K => ∑ i, w (b i))
  refine ⟨max 0 c, le_max_left .., b, fun i => ?_,
    fun w => (hc w).trans (exp_le_exp.mpr (le_max_right ..))⟩
  rw [show b i = integralBasis K (e.symm i) from Basis.reindex_apply .., integralBasis_apply]
  exact (RingOfIntegers.basis K (e.symm i)).prop

theorem weak_approx_inf (c : InfinitePlace K → K) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) : ∃ x : K, ∀ w : InfinitePlace K, w (x - c w) < r w := by
  obtain ⟨x, hx⟩ := Place.weak_approx Place.inf_injective Set.finite_univ
    (fun w => algebraMap K _ (c w)) (ε := r) (fun w _ => hr w)
  refine ⟨x, fun w => ?_⟩
  have h := hx w trivial
  rwa [← map_sub, Place.norm_algebraMap] at h

private theorem floor_shift (q : ℚ) {t : ℝ} (ht : 1 ≤ t) (n : Fin (⌊t⌋₊+1)) :
    ‖((⌊q⌋+n : ℤ) : ℚ) - q‖ ≤ t := by
  change |((_ : ℚ) : ℝ)| ≤ _
  push_cast
  have hl : (⌊q⌋ : ℝ) ≤ q := by exact_mod_cast Int.floor_le q
  have hu : (q : ℝ) < ⌊q⌋ + 1 := by exact_mod_cast Int.lt_floor_add_one q
  have hn : (n : ℝ) ≤ t :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ n.isLt)).trans (Nat.floor_le (by linarith))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem many_integral_near_inf (c : InfinitePlace K → K) {t : ℝ} (ht : 0 ≤ t) :
    ∃ s : Finset K, exp (finrank ℚ K * t) < s.card ∧
      ∀ x ∈ s, IsIntegral ℤ x ∧ ∀ w : InfinitePlace K, w (x - c w) ≤ exp (t + spanLoss K + 2) := by
  obtain ⟨b, hb, hw⟩ := exists_basis_spanLoss K
  obtain ⟨y, hy⟩ := weak_approx_inf c (fun _ => 1) (fun _ => one_pos)
  let Grid := Fin (finrank ℚ K) → Fin (⌊exp t⌋₊+1)
  let z (n : Grid) (i) : ℤ := ⌊b.repr y i⌋ + (n i)
  let x (n : Grid) := ∑ i, (z n i : ℚ) • b i
  have repr (n : Grid) (i) : b.repr (x n) i = z n i :=
    congrFun (b.repr_sum_self _) i
  have inj : Function.Injective x := by
    intro n m e
    funext i
    have : (z n i : ℚ) = z m i := by rw [← repr, e, repr]
    apply Fin.ext
    simpa [z] using this
  refine ⟨Finset.univ.image x, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, exp_nat_mul]
    push_cast
    exact pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (exp_pos _).le Module.finrank_pos.ne'
  rintro _ hx
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
  constructor
  · apply IsIntegral.sum
    intro i _
    rw [Rat.smul_def, Rat.cast_intCast]
    exact (isIntegral_algebraMap).mul (hb i)
  intro w
  have h : w (x n - y) ≤ exp (t + (spanLoss K + 1)) := by
    rw [exp_add, ← b.sum_repr (x n - y)]
    refine le_trans (b := ∑ i, w _) (w.1.sum_le ..) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw w) (exp_pos _).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Rat.smul_def, map_mul, InfinitePlace.map_ratCast, map_sub, Finsupp.sub_apply, repr]
    exact mul_le_mul_of_nonneg_right
      (floor_shift _ (one_le_exp ht) (n i)) (w.1.nonneg _)
  rw [← sub_add_sub_cancel (x n) y,
    show t + spanLoss K + 2 = t + (spanLoss K + 1) + 1 by ring, exp_add]
  refine le_trans (b := w (x n - y) + w (y - c w)) (w.1.add_le ..) ?_
  have h1 := one_le_exp (show 0 ≤ t + (spanLoss K + 1) by linarith [spanLoss_nonneg K])
  linear_combination h + (hy w).le + h1 + exp (t + (spanLoss K + 1)) * add_one_le_exp 1

theorem cover_fin {R : Place K → ℝ} (hR : Light R)
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1) :
    ∃ x : K, ∀ v, ¬ v.IsInf → v.abv (x - c v) ≤ exp (R v) := by
  have hc' : ∀ᶠ w : FinPlace K in cofinite,
      ‖algebraMap K w.place.Completion (c w.place)‖ ≤ 1 := by
    simp_rw [Place.norm_algebraMap]
    exact Place.eventually_iff_fin.mp hc
  obtain ⟨x, hx⟩ := FinPlace.strong_approx _ hc'
    (fun w => exp_pos (R (.fin w)))
    ((Place.eventually_iff_fin.mp hR.eventually).mono (fun w hw => one_le_exp hw.ge))
  refine ⟨x, ?_⟩
  rintro (w | w) h
  · exact (h rfl).elim
  · simpa only [← map_sub, Place.norm_algebraMap] using hx w

theorem cover_many {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hm : t + fieldLoss K - 50 ≤ mean R) :
    ∃ s : Finset K, exp (finrank ℚ K * t) < s.card ∧
      ∀ x ∈ s, ∀ v, v.abv (x - c v) ≤ exp (R v) := by
  let C := t + spanLoss K + 2
  have h := hR.hasMean.sub (hasMean_arch C)
  obtain ⟨a, ha0, ha⟩ := exists_small_scalar h.light
    (fun v hv => by rw [arch_eq_zero hv, sub_zero]; exact hf v hv)
    (by rw [h.eq]; unfold fieldLoss at hm; unfold C; linarith)
  obtain ⟨y, hy⟩ := cover_fin hR c hc
  obtain ⟨s, hcard, hs⟩ := many_integral_near_inf (fun w => (c (.inf w) - y) / a) ht
  have inj : Function.Injective (fun z => y + a * z) :=
    fun _ _ e => mul_left_cancel₀ ha0 (add_left_cancel e)
  refine ⟨s.image (fun z => y + a * z), by rw [Finset.card_image_of_injective _ inj]; exact hcard,
    fun x hx v => ?_⟩
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  specialize ha v
  match v with
  | .inf w =>
    rw [arch_eq (show (Place.inf w).IsInf from rfl)] at ha
    have he (b : K) : y + a*z - b = a * (z - (b-y)/a) := by
      rw [mul_sub, mul_div_cancel₀ _ ha0]; abel
    rw [he, map_mul]
    refine (mul_le_mul ha ((hs z hz).2 w) (w.1.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, sub_add_cancel]
  | .fin w =>
    have hw : ¬ (Place.fin w).IsInf := by simp
    rw [arch_eq_zero hw, sub_zero] at ha
    rw [add_sub_right_comm]
    refine (w.isNonarchimedean ..).trans (max_le (hy _ hw) ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_right (w.abv.nonneg _)
      ((FinPlace.isIntegral_iff z).mp (hs z hz).1 w)).trans ha

theorem cover_ne {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (hm : fieldLoss K - 50 ≤ mean R)
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1)
    (y : K) :
    ∃ a : K, a ≠ y ∧ ∀ v, v.abv (a - c v) ≤ exp (R v) := by
  obtain ⟨s, hcard, hs⟩ := cover_many hR hf c hc le_rfl (by rwa [zero_add])
  rw [mul_zero, exp_zero, Nat.one_lt_cast] at hcard
  obtain ⟨x, hx, z, hz, hxz⟩ := Finset.one_lt_card.mp hcard
  rcases eq_or_ne x y with rfl | h
  · exact ⟨z, hxz.symm, hs z hz⟩
  · exact ⟨x, h, hs x hx⟩

theorem ScalarCover.assemblyStep : ScalarCover where
  cover hR hf hm c hc := cover_ne hR hf (by linarith) c
    ((show ∀ᶠ v in cofinite, c v = 0 from hc).mono (fun v hv => by simp [hv])) _

/-! ## Finiteness -/

theorem finite_box {R : Place K → ℝ} (hR : Light R) :
    {x : K | ∀ v, v.abv x ≤ exp (R v)}.Finite := by
  have hf : Function.HasFiniteSupport (fun v : FinPlace K => -R (.fin v)) :=
    Place.eventually_iff_fin.mp hR.neg.eventually
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (FractionalIdeal.coeToSubmodule_ne_bot.mpr
      (FinPlace.idealOfBox_ne_zero (fun v => -R (.fin v))))
  obtain ⟨C, hC⟩ := exists_exp_upper
    (fun w : InfinitePlace K => w a * exp (R (.inf w)))
  refine (Embeddings.finite_of_norm_le K ℂ (exp C)).of_injOn ?_ (mul_right_injective₀ ha0).injOn
  intro x hx
  refine ⟨(FinPlace.isIntegral_iff _).mpr (fun v => ?_), fun φ => ?_⟩
  · rw [map_mul]
    refine (mul_le_mul ((FinPlace.mem_idealOfBox hf _).mp ha v) (hx (.fin v))
      (v.abv.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, neg_add_cancel, exp_zero]
  · rw [map_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hx (.inf (.mk φ))) (norm_nonneg _)).trans (hC (.mk φ))

variable {V : Type*}
variable {g : Place K → V → ℝ} {E : Place K → ℝ}

theorem ball_mono : Monotone (ball g) :=
  fun _ _ h _ hx v => (hx v).trans (exp_le_exp.mpr (arch_mono v h))

theorem Rounds.mean_nonneg (h : Rounds g E) : 0 ≤ mean E :=
  hasMean_zero.le h.light.hasMean h.nonneg

variable [AddCommGroup V] [Module K V]

theorem Good.zero_mem_ball (hg : Good g) (t) : (0 : V) ∈ ball g t :=
  fun v => (hg.map_zero v).trans_le (exp_pos _).le

theorem Good.height_le_of_mem (hg : Good g) {x : V} {t : ℝ}
    (hx : x ∈ ball g t) (hne : x ≠ 0) : height g x ≤ t :=
  (hg.height_le hne (light_arch t) hx).trans_eq (mean_arch _)

theorem Good.finite [FiniteDimensional K V] (hg : Good g) (t : ℝ) :
    (ball g t).Finite := by
  let b := Module.finBasis K V
  obtain ⟨E, hE, hl⟩ := hg.lower_finite b.coord
  refine (Set.Finite.pi' (fun _ => finite_box (hE.add (light_arch t)))).of_injOn
    ?_ b.equivFun.injective.injOn
  intro x hx i v
  rw [exp_add]
  exact (hl v x i).trans (mul_le_mul_of_nonneg_left (hx v) (exp_pos _).le)

theorem Good.card_pos [FiniteDimensional K V] (hg : Good g) (t : ℝ) :
    (0 : ℝ) < (ball g t).ncard :=
  Nat.cast_pos.mpr ((Set.ncard_pos (hg.finite t)).mpr ⟨_, hg.zero_mem_ball _⟩)

/-! ## Many scalar multiples -/

theorem Good.cover_smul (hg : Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : height g x + baseLoss E ≤ t)
    (c : Place K → K) (hc : Function.HasFiniteSupport c) :
    ∃ s : Finset K, exp (finrank ℚ K * (t - height g x - baseLoss E)) < s.card ∧
      ∀ a ∈ s, ∀ v, g v ((a - c v) • x) ≤ exp (arch v (t - 1)) := by
  have h (v) : ∃ r, log (g v x) ≤ r ∧ r ≤ log (g v x) + E v ∧
      (¬ v.IsInf → ∃ a, v.abv a = exp r) := by
    by_cases hv : v.IsInf
    · exact ⟨_, le_rfl, le_add_of_nonneg_right (hE.nonneg v), fun hf => absurd hv hf⟩
    obtain ⟨a, ha, ha'⟩ := hE.up v hv x
    have ha0 := (hg.pos v hx).trans_le ha
    exact ⟨_, log_le_log (hg.pos v hx) ha,
      log_le_of_le_exp_mul ha0 ha', fun _ => ⟨a, (exp_log ha0).symm⟩⟩
  choose r rl ru rf using h
  have hr : Light r := by
    rw [light_iff_eventually]
    filter_upwards [(hg.light_log x).eventually, hE.light.eventually] with v h₁ h₂
    linarith [rl v, ru v]
  have hR := (hasMean_arch (t - 1)).sub hr.hasMean
  have hr' := hr.hasMean.le ((hg.hasMean_height x).add hE.light.hasMean) ru
  obtain ⟨s, hcard, hs⟩ := cover_many hR.light
    (fun v hv => by
      obtain ⟨a, ha⟩ := rf v hv
      exact ⟨a⁻¹, by rw [map_inv₀, ha, arch_eq_zero hv, zero_sub, exp_neg]⟩)
    c ((show ∀ᶠ v in cofinite, c v = 0 from hc).mono (fun v hv => by simp [hv]))
    (show 0 ≤ t - height g x - baseLoss E by linarith)
    (by rw [hR.eq, baseLoss]; linarith)
  refine ⟨s, hcard, fun a ha v => ?_⟩
  rw [hg.smul]
  refine (mul_le_mul (hs a ha v)
    ((log_le_iff_le_exp (hg.pos v hx)).mp (rl v))
    (hg.nonneg v _) (exp_pos _).le).trans ?_
  rw [← exp_add, sub_add_cancel]

theorem Good.represent (hg : Good g) (hE : Rounds g E) (x : V) :
    ∃ a : K, a ≠ 0 ∧ a • x ∈ ball g (height g x + fieldLoss K + mean E) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, one_ne_zero, by rw [smul_zero]; exact hg.zero_mem_ball _⟩
  obtain ⟨s, hcard, hs⟩ := hg.cover_smul hE hx le_rfl _ (Function.hasFiniteSupport_zero)
  rw [add_sub_cancel_left, sub_self, mul_zero, exp_zero, Nat.one_lt_cast] at hcard
  obtain ⟨a, ha, hne⟩ := (Finset.one_lt_card_iff_nontrivial.mp hcard).exists_ne 0
  refine ⟨a, hne, ball_mono (a := height g x + baseLoss E - 1)
    (by unfold baseLoss; linarith) (fun v => ?_)⟩
  simpa using hs a ha v

theorem Good.discrete [FiniteDimensional K V] (hg : Good g) :
    DiscreteCost K Set.univ (height g) where
  span := Submodule.span_univ
  finite t := by
    obtain ⟨E, hE⟩ := hg.exists_rounds
    refine ((hg.finite (t + fieldLoss K + mean E)).image (height g)).subset ?_
    rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
    obtain ⟨a, ha, ha'⟩ := hg.represent hE x
    exact ⟨_, ball_mono (by gcongr) ha', hg.height_smul ha x⟩

/-! ## Counting in fibers -/

theorem exists_step_gap (w : FinPlace K) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, r < t ∧ ∀ a, w.abv a < t → w.abv a ≤ r := by
  obtain ⟨i, hl, hu⟩ := exists_mem_Ico_zpow hr w.one_lt_step
  refine ⟨_, hu, fun a ha => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using hr.le
  rw [w.abv_eq_step ha0, zpow_lt_zpow_iff_right₀ w.one_lt_step, Int.lt_add_one_iff] at ha
  rw [w.abv_eq_step ha0]
  exact (zpow_right_mono₀ w.one_lt_step.le ha).trans hl

omit [NumberField K] in
theorem sub_of_mkQ_eq {x y z : V} (e : (K ∙ x).mkQ y = (K ∙ x).mkQ z) :
    ∃ a : K, a • x = y - z :=
  Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero (K ∙ x)).mp (by
    rw [← Submodule.mkQ_apply, map_sub, e, sub_self]))

theorem IsGauge.lift_eq_of_nonarch {x : V} {v : Place K} {f : V → ℝ} (hf : IsGauge v f)
    (hv : ¬ v.IsInf) (hx : x ≠ 0) (y : V ⧸ (K ∙ x)) :
    ∃ z, (K ∙ x).mkQ z = y ∧ f z = Gauge.quotient f (K ∙ x).mkQ y := by
  match v with
  | .inf _ => exact (hv rfl).elim
  | .fin w =>
    have hp := (K ∙ x).mkQ_surjective
    have hq := hf.quotient hp
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by rw [map_zero], by rw [hf.map_zero, hq.map_zero]⟩
    have hx' := hf.pos hx
    obtain ⟨t, ht, h⟩ := exists_step_gap w (div_pos (hq.pos hy) hx')
    obtain ⟨z, e, hzt⟩ := exists_lift_lt hp ((div_lt_iff₀ hx').mp ht)
    refine ⟨z, e, le_antisymm ?_ (by rw [← e]; exact hf.quotient_le ..)⟩
    by_contra! hz
    obtain ⟨u, e', hu⟩ := exists_lift_lt hp hz
    obtain ⟨a, ha⟩ := sub_of_mkQ_eq (e.trans e'.symm)
    have eaz : w.abv a * f x = f z := by
      rw [show w.abv a * f x = f (a • x) from (hf.smul ..).symm, ha, sub_eq_add_neg]
      refine le_antisymm ((hf.nonarch hv ..).trans
        (max_le le_rfl ((hf.map_neg _).trans_le hu.le))) ?_
      exact (le_max_iff.mp ((show f z = f (z + -u + u) by rw [neg_add_cancel_right]).trans_le
        (hf.nonarch hv ..))).resolve_right hu.not_ge
    have hle := (le_div_iff₀ hx').mp (h a ((mul_lt_mul_iff_left₀ hx').mp (eaz.trans_lt hzt)))
    exact hz.not_ge (eaz.symm.trans_le hle)

theorem Rounds.quotient_line (hE : Rounds g E) (hg : Good g) {x : V} (hx : x ≠ 0) :
    Rounds (fun v => quotient (g v) (K ∙ x).mkQ) E where
  light := hE.light
  nonneg := hE.nonneg
  up v hv y := by
    obtain ⟨z, -, e⟩ := (hg.isGauge v).lift_eq_of_nonarch hv hx y
    rw [← e]; exact hE.up v hv z

theorem Good.fiber_many (hg : Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : height g x + baseLoss E ≤ t) {s r : ℝ} (hr : exp s + exp t ≤ exp r)
    {y : V ⧸ (K ∙ x)} (hy : y ∈ ball (fun v => Gauge.quotient (g v) (K ∙ x).mkQ) s) :
    ∃ u : Finset V, exp (finrank ℚ K * (t - height g x - baseLoss E)) ≤ u.card ∧
      ∀ z ∈ u, z ∈ ball g r ∧ (K ∙ x).mkQ z = y := by
  have hp := (K ∙ x).mkQ_surjective
  obtain ⟨z, hz⟩ := hp y
  let B (v : Place K) := exp (arch v s) + arch v (exp t / 2)
  have lift (v) : ∃ w, (K ∙ x).mkQ w = y ∧ g v w ≤ B v := by
    by_cases hv : IsArch v
    · obtain ⟨w, hw, h⟩ := exists_lift_lt hp (c := B v)
        ((hy v).trans_lt (lt_add_of_pos_right _ (by rw [arch_eq hv]; positivity)))
      exact ⟨w, hw, h.le⟩
    · obtain ⟨w, hw, e⟩ := (hg.isGauge v).lift_eq_of_nonarch hv hx y
      exact ⟨w, hw, e.trans_le ((hy v).trans (by simp [B, arch_eq_zero hv]))⟩
  choose a ha using (show ∀ v, ∃ a : K, g v (z + a • x) ≤ B v by
    intro v
    obtain ⟨w, hw, h⟩ := lift v
    obtain ⟨a, e⟩ := sub_of_mkQ_eq (hw.trans hz.symm)
    exact ⟨a, by rw [e, add_sub_cancel]; exact h⟩)
  let c (v) := if g v z ≤ B v then 0 else a v
  have hc (v) : g v (z + c v • x) ≤ B v := by
    unfold c; split
    · rwa [zero_smul, add_zero]
    · exact ha v
  have hcf : ∀ᶠ v in cofinite, c v = 0 := by
    obtain ⟨F, hF, h⟩ := hg.upper z
    filter_upwards [hF.eventually, (light_arch s).eventually,
      (light_arch (exp t / 2)).eventually] with v h1 h2 h3
    exact ite_eq_left ((h v).trans (by simp [B, h1, h2, h3]))
  obtain ⟨u, hcard, hu⟩ := hg.cover_smul hE hx ht c hcf
  have inj : Function.Injective (fun b : K => z + b • x) :=
    fun _ _ h => smul_left_injective K hx (add_left_cancel h)
  refine ⟨u.image (fun b => z + b • x), by
    rw [Finset.card_image_of_injective _ inj]; exact hcard.le, ?_⟩
  intro w hw
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨fun v => ?_, ?_⟩
  · rw [show z + b • x = z + c v • x + (b - c v) • x by
      rw [sub_smul]; abel]
    by_cases hv : IsArch v
    · refine ((hg.seminorm v).add_le ..).trans
        ((add_le_add (hc v) (hu b hb v)).trans ?_)
      have hhalf : exp (t - 1) ≤ exp t / 2 := by
        rw [exp_sub]
        gcongr
        linarith [add_one_le_exp (1:ℝ)]
      simp only [B, arch_eq hv]
      linarith only [hr, hhalf]
    · exact ((hg.seminorm v).nonarch hv ..).trans
        ((max_le_max (hc v) (hu b hb v)).trans (by simp [B, arch_eq_zero hv]))
  · have : (K ∙ x).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_span_singleton_self _)
    rw [map_add, map_smul, this, smul_zero, add_zero, hz]

/-! ## Asymptotic lower count -/

private theorem card_lower {X Y : Type*} [DecidableEq Y] {s : Set X} {u : Set Y}
    (hs : s.Finite) (hu : u.Finite) (f : X → Y) {C : ℝ}
    (h : ∀ y ∈ u, ∃ w : Finset X, C ≤ w.card ∧ ∀ x ∈ w, x ∈ s ∧ f x = y) :
    u.ncard * C ≤ s.ncard := by
  rw [Set.ncard_eq_toFinset_card s hs, Set.ncard_eq_toFinset_card u hu]
  calc
    _ = ∑ _ ∈ hu.toFinset, C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ hu.toFinset, ({x ∈ hs.toFinset | f x = y}.card : ℝ) := by
      refine Finset.sum_le_sum (fun y hy => ?_)
      obtain ⟨w, hw, hw'⟩ := h y (hu.mem_toFinset.mp hy)
      exact hw.trans (Nat.cast_le.mpr (Finset.card_le_card (fun x hx =>
        Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr (hw' x hx).1, (hw' x hx).2⟩)))
    _ ≤ _ := by
      rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]
      exact Nat.cast_le.mpr (Finset.card_filter_le ..)

variable [FiniteDimensional K V]

theorem Good.logCount_nonneg (hg : Good g) (t : ℝ) : 0 ≤ logCount g t :=
  div_nonneg (log_nonneg (by exact_mod_cast Nat.cast_pos.mp (hg.card_pos t))) finrank_pos.le

theorem Good.logCount_le_iff (hg : Good g) (t r : ℝ) :
    logCount g t ≤ r ↔ (ball g t).ncard ≤ exp (finrank ℚ K * r) := by
  rw [logCount, div_le_iff₀' finrank_pos, log_le_iff_le_exp (hg.card_pos t)]

theorem Good.le_logCount_iff (hg : Good g) (t r : ℝ) :
    r ≤ logCount g t ↔ exp (finrank ℚ K * r) ≤ (ball g t).ncard := by
  rw [logCount, le_div_iff₀' finrank_pos, le_log_iff_exp_le (hg.card_pos t)]

theorem Good.fiber_count (hg : Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : height g x + baseLoss E ≤ t) {s r : ℝ} (hr : exp s + exp t ≤ exp r) :
    logCount (fun v => Gauge.quotient (g v) (K ∙ x).mkQ) s +
      (t - height g x - baseLoss E) ≤ logCount g r := by
  have hq := hg.quotient (K ∙ x).mkQ_surjective
  rw [hg.le_logCount_iff, mul_add, exp_add]
  exact (mul_le_mul_of_nonneg_right ((hq.le_logCount_iff s _).mp le_rfl)
    (exp_pos _).le).trans (card_lower (hg.finite r) (hq.finite s) (K ∙ x).mkQ
      (fun _ => hg.fiber_many hE hx ht hr))

theorem Good.eventually_le_logCount (hg : Good g) (hE : Rounds g E)
    {N : ℝ} (hN : finrank K V ≤ N) :
    ∀ᶠ t in atTop,
      finrank K V * (t - baseLoss E - log N) - cost g ≤
        logCount g (t + log (finrank K V + 1)) := by
  induction hr : finrank K V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    cases subsingleton_or_nontrivial V
    · refine Eventually.of_forall fun t => ?_
      rw [cost_subsingleton, ← hr, Module.finrank_zero_of_subsingleton,
        Nat.cast_zero, zero_mul, sub_zero]
      exact hg.logCount_nonneg _
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have hq := hg.quotient (K ∙ x).mkQ_surjective
    have hE' := hE.quotient_line hg hx
    have h1 : finrank K (K ∙ x) = 1 := finrank_span_singleton hx
    have hn := (K ∙ x).finrank_quotient_add_finrank
    rw [h1] at hn
    have hN' : finrank K (V ⧸ (K ∙ x)) ≤ N :=
      le_trans (Nat.cast_le.mpr (by omega)) hN
    have ih' := ih _ (show finrank K (V ⧸ (K ∙ x)) < n by omega) hq hE' hN' rfl
    filter_upwards [ih', eventually_ge_atTop (height g x + baseLoss E)] with t hi ht
    let z : K ∙ x := ⟨x, Submodule.mem_span_singleton_self x⟩
    have hc := hg.le_cost_submodule_quotient (K ∙ x)
    rw [(hg.submodule _).cost_line h1 (show z ≠ 0 from fun h => hx (congrArg Subtype.val h)),
      h1, Nat.cast_one, one_mul] at hc
    change height g x + _ ≤ _ at hc
    rw [← hr, ← hn, Nat.cast_add, Nat.cast_one]
    refine le_trans ?_ (hg.fiber_count hE hx ht (s := t + log (finrank K (V ⧸ (K ∙ x)) + 1))
      (by rw [exp_add, exp_add, exp_log (by positivity), exp_log (by positivity), mul_add _ _ 1,
        mul_one]; ring_nf; exact le_rfl))
    linear_combination hi + hc + log_le_log (Nat.cast_pos.mpr (by omega)) hN

/-! ## Parity upper bound -/

theorem finrank_span_int {S : Set V} (hS : S.Finite)
    (W : Submodule K V) (h : S ⊆ W) :
    finrank ℤ (Submodule.span ℤ S) ≤ finrank K W * finrank ℚ K := by
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans K
  have := Module.Finite.span_of_finite ℤ hS
  let b := Module.finBasis ℤ (Submodule.span ℤ S)
  let f : Submodule.span ℤ S →ₗ[ℤ] W :=
    Submodule.inclusion (p' := W.restrictScalars ℤ) (Submodule.span_le.mpr h)
  have hf := b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective _))
  let := Module.compHom W (algebraMap ℚ K)
  have : Module.Finite ℚ W := Module.Finite.trans K _
  rw [mul_comm, Module.finrank_mul_finrank, ← Fintype.card_fin (finrank ℤ _)]
  exact ((LinearIndependent.iff_fractionRing ℤ ℚ).mp hf).fintype_card_le_finrank

theorem Good.finrank_ball (hg : Good g) (t) :
    finrank ℤ (Submodule.span ℤ (ball g t)) ≤
      finrank K (lowSpan K Set.univ (height g) t) * finrank ℚ K := by
  refine finrank_span_int (hg.finite t) _ (fun x hx => ?_)
  rcases eq_or_ne x 0 with rfl | h
  · exact Submodule.zero_mem _
  exact mem_lowSpan (Set.mem_univ _) (hg.height_le_of_mem hx h)

omit [FiniteDimensional K V] in
theorem Good.half (hg : Good g) (t) (x)
    (hx : x ∈ Submodule.span ℤ (ball g t)) (h : x + x ∈ ball g t) :
    x ∈ ball g (t - log 2) := by
  intro v
  by_cases hv : IsArch v
  · have h' := h v
    have h2 : abv v 2 = 2 := by
      match v with
      | .inf w =>
        change w 2 = _
        rw [← Rat.cast_ofNat, w.map_ratCast]; change |((2:ℚ):ℝ)| = 2; norm_num
      | .fin w => simp at hv
    rw [← two_smul K, hg.smul, h2, arch_eq hv] at h'
    rw [arch_eq hv, exp_sub, exp_log (by norm_num)]
    exact (le_div_iff₀' zero_lt_two).mpr h'
  · let S : AddSubgroup V :=
      { carrier := {x | g v x ≤ 1}
        zero_mem' := (hg.map_zero v).trans_le zero_le_one
        add_mem' := fun ha hb => ((hg.seminorm v).nonarch hv ..).trans (max_le ha hb)
        neg_mem' := fun ha => ((hg.seminorm v).map_neg _).trans_le ha }
    rw [arch_eq_zero hv, exp_zero]
    have hs : Submodule.span ℤ (ball g t) ≤ S.toIntSubmodule :=
      Submodule.span_le.mpr fun y hy =>
        (hy v).trans (by rw [arch_eq_zero hv, exp_zero])
    exact hs hx

theorem Good.bound (hg : Good g) (t) :
    ∀ (Y : Set V), Y.Finite → (∀ x ∈ Y, ∀ y ∈ Y, x - y ∈ ball g t) →
      Y.ncard ≤ exp (finrank ℚ K * profile g (t + log 2)) := by
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans K
  have hsplit := Parity.count (Finset.range (finrank K V)) (finrank ℚ K) (ball g)
    (fun s i => exp (s - minHeight g i)) (· - log 2)
    (fun s i => by
      rw [sub_right_comm, exp_sub, exp_log (by norm_num), mul_div_cancel₀ _ two_ne_zero])
    hg.finite hg.half (fun s => by
      simp only [one_le_exp_iff, sub_nonneg]
      rw [minHeight, hg.discrete.range_filter, Finset.card_range]
      exact hg.finrank_ball s) t
  intro Y hY h
  rw [exp_nat_mul, profile, exp_sum]
  refine (hsplit.ncard_le hY h).trans_eq (congrArg (· ^ finrank ℚ K)
    (Finset.prod_congr rfl (fun i _ => ?_)))
  rw [exp_monotone.map_max, exp_zero, add_comm t, add_sub_assoc, exp_add, exp_log (by norm_num)]

omit [FiniteDimensional K V] in
theorem profile_le {s t r : ℝ} (hr : 0 ≤ r) (h : s ≤ t + r) :
    profile g s ≤ profile g t + finrank K V * r := by
  have e : ∑ _ ∈ Finset.range (finrank K V), r = finrank K V * r := by simp
  rw [profile, profile, ← e, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => max_le
    (add_nonneg (le_max_left ..) hr)
    (le_trans (by linarith) (add_le_add_left (le_max_right ..) r))

theorem Good.logCount_le (hg : Good g) (t) :
    logCount g t ≤ profile g t + finrank K V * 2 := by
  have hlog : log 2 ≤ 1 := (log_le_iff_le_exp zero_lt_two).mpr (by linarith [add_one_le_exp (1:ℝ)])
  refine le_trans ?_ (profile_le (s := t + log 2 + log 2) zero_le_two (by linarith))
  refine (hg.logCount_le_iff ..).mpr (hg.bound _ _ (hg.finite t) ?_)
  intro x hx y hy v
  by_cases hv : IsArch v
  · refine ((hg.seminorm v).sub_le ..).trans ((add_le_add (hx v) (hy v)).trans ?_)
    rw [arch_eq hv, arch_eq hv, exp_add, exp_log (by norm_num), mul_two]
  · rw [sub_eq_add_neg, arch_eq_zero hv, ← arch_eq_zero hv t]
    exact ((hg.seminorm v).nonarch hv ..).trans
      (max_le (hx v) (((hg.seminorm v).map_neg y).trans_le (hy v)))

/-! ## Counting for all radii -/

theorem Good.le_logCount (hg : Good g) (hE : Rounds g E) (t : ℝ) :
    profile g t ≤ logCount g (t + loss (finrank K V) E) := by
  obtain ⟨b, -, he⟩ := hg.discrete.exists_basis rfl
  have h (i : Fin (finrank K V)) : ∃ u : Finset K,
      exp (finrank ℚ K * max 0 (t - minHeight g i)) ≤ u.card ∧
      ∀ a ∈ u, a • b i ∈ ball g (t + baseLoss E - 1) := by
    rw [show minHeight g i = _ from (he i).symm]
    rcases le_total t (height g (b i)) with hi | hi
    · rw [max_eq_left (sub_nonpos.mpr hi)]
      exact ⟨{0}, by simp, by simpa using hg.zero_mem_ball _⟩
    obtain ⟨u, hu, hu'⟩ := hg.cover_smul hE (b.ne_zero i)
      (t := t + baseLoss E) (by gcongr) _ Function.hasFiniteSupport_zero
    rw [add_sub_right_comm, add_sub_cancel_right] at hu
    rw [max_eq_right (sub_nonneg.mpr hi)]
    exact ⟨u, hu.le, fun a ha v => by simpa using hu' a ha v⟩
  choose u hu hu' using h
  rw [hg.le_logCount_iff, profile, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, exp_sum]
  refine prod_le_card_of_basis (hg.finite _) b (fun _ => (exp_pos _).le) u hu (fun a ha v => ?_)
  refine ((hg.seminorm v).sum_bound' (exp_pos _).le (fun i => hu' i _ (ha i) v)).trans ?_
  rw [← exp_add, exp_le_exp, ← arch_add, Fintype.card_fin]
  apply arch_mono
  have hlog : log (finrank K V) ≤ log (finrank K V + 1) := by
    rcases Nat.eq_zero_or_pos (finrank K V) with h | h
    · simp [h]
    exact log_le_log (by positivity) (by simp)
  unfold baseLoss loss
  linarith [log_natCast_nonneg (finrank K V)]

theorem Good.abs_logCount (hg : Good g) (hE : Rounds g E) (t : ℝ) :
    |logCount g t - profile g t| ≤ finrank K V * loss (finrank K V) E := by
  have hL : 2 ≤ loss (finrank K V) E := by
    unfold loss
    linarith [fieldLoss_ge K, hE.mean_nonneg, log_nonneg (show 1 ≤ (finrank K V:ℝ)+1 by simp)]
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  constructor
  · exact (hg.logCount_le t).trans (by gcongr)
  · refine (profile_le (t := t - loss (finrank K V) E) (zero_le_two.trans hL)
      (by linarith)).trans (add_le_add ?_ le_rfl)
    simpa using hg.le_logCount hE (t - loss (finrank K V) E)

/-! ## Sum of minima -/

theorem Good.cost_le_sum_min (hg : Good g) :
    cost g ≤ ∑ i ∈ Finset.range (finrank K V), minHeight g i := by
  obtain ⟨b, -, he⟩ := hg.discrete.exists_basis rfl
  rw [← Fin.sum_univ_eq_sum_range]
  exact (hg.cost_le_sum_height b).trans_eq (Finset.sum_congr rfl (fun i _ => he i))

theorem Good.sum_minHeight (hg : Good g) (hE : Rounds g E) :
    (∑ i ∈ Finset.range (finrank K V), minHeight g i) - cost g ∈
      Set.Icc 0 (finrank K V * loss (finrank K V) E) := by
  refine ⟨sub_nonneg.mpr hg.cost_le_sum_min, ?_⟩
  obtain ⟨C, hC⟩ := ((Finset.range (finrank K V)).finite_toSet.image (minHeight g)).bddAbove
  have hlog := log_nonneg (show 1 ≤ (finrank K V:ℝ)+1 by simp)
  obtain ⟨t, ht, h⟩ := ((eventually_ge_atTop C).and
    (hg.eventually_le_logCount hE (N := finrank K V + 1) (by simp))).exists
  have h' := h.trans (hg.logCount_le _)
  have he i (hi : i ∈ Finset.range (finrank K V)) :
      max 0 (t + log (finrank K V + 1) - minHeight g i) =
        t + log (finrank K V + 1) - minHeight g i :=
    max_eq_right (sub_nonneg.mpr ((hC ⟨i, hi, rfl⟩).trans
      (ht.trans (le_add_of_nonneg_right hlog))))
  rw [profile, Finset.sum_congr rfl he, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h'
  have he' : baseLoss E + 2 * log (finrank K V + 1) + 2 ≤ loss (finrank K V) E := by
    unfold baseLoss loss; linarith only [hlog]
  linear_combination h' + (finrank K V : ℝ) * he'

theorem MinkowskiLaws.assemblyStep : MinkowskiLaws where
  finite := Good.finite
  height_le hg := hg.height_le_of_mem
  represent hg := hg.represent
  discrete := Good.discrete
  sum_minHeight hg := hg.sum_minHeight
  log_count hg := hg.abs_logCount

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Local
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Subspace property and local test systems

Definitions for the Diophantine side of paper 6.

* `IntegerProduct`: formulation of a subspace property on integer vectors.
* `Tests`: weighted finite family of local rows.
* `Tests.Pulls`: filtered maps.
* `Tests.cost`: maximum total weight of a test basis.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods


namespace Tests

open Module

variable {K L V W : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-! ## Matrix input -/

variable {J d : Type} [Finite J]

lemma ofMatrix_apply [Fintype d] (M : Matrix J d L) (a : J → ℝ) (j : J)
    (x : d → K) :
    (ofMatrix K M a).row j x = M.mulVec (fun i => algebraMap K L (x i)) j := by
  change ((Pi.basisFun K d).constr L (M j)) x = ∑ i, _
  simp [Basis.constr_apply_fintype, Algebra.smul_def, mul_comm]

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Marks
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_exp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qFinPlace_resPrime _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Marked places

Finite sets of marked places containing all infinite places, for paper 6.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open OAI.NumberTheory.Transcendence.Arith NumberField

namespace Marks

variable {K : Type} [Field K] [NumberField K]
variable (S : Marks K)

lemma mem_of_isInf {v : Place K} (h : v.IsInf) : v ∈ S := by
  cases v
  · simp
  · simp at h

lemma prod {A : Type*} [CommMonoid A] (f : S → A) :
    (∏ v : S, f v) =
      (∏ v, f (S.inf v)) * ∏ p, f (S.fin p) := by
  rw [← Equiv.prod_comp S.equiv f, Fintype.prod_sum_type]
  rfl

end Marks

/-! ## Ordinary height and joint property -/

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Algebra
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regular forms on affine curves, and their classes

* Calculus of regular differentials `omegaMap` etc for maps of curves
* Pullback of classes `HdR.map` and change of field `HdR.isBaseChange`
* Stability of `SmoothCurve` under étale extensions and base change
-/

section
noncomputable section

open KaehlerDifferential TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

variable {k A B C : Type*} [Field k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

section Pushout

variable (k K A B : Type*) [Field k] [Field K] [CommRing A] [CommRing B]
  [Algebra k K] [Algebra k A] [Algebra k B] [Algebra K B] [Algebra A B]
  [IsScalarTower k K B] [IsScalarTower k A B]

attribute [local instance] SMulCommClass.of_commMonoid

lemma SmoothCurve.of_isPushout [Algebra.IsPushout k K A B] [SmoothCurve k A] :
    SmoothCurve K B := by
  let := Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv k K A B)
  constructor
  funext x
  rw [Module.rankAtStalk_eq_of_equiv (tensorKaehlerEquiv k K A B).symm,
    Module.rankAtStalk_baseChange x, SmoothCurve.rankAtStalk]
  rfl

end Pushout

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
instance instSmoothCurveTensorProduct (K : Type*) [Field K] [Algebra k K] [SmoothCurve k A] :
    SmoothCurve K (K ⊗[k] A) :=
  SmoothCurve.of_isPushout k K A _

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_PeriodBasic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.finiteIndex_GK _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic periods

We can feed the raw period definition data with coefficients over any
field embedded in the algebraic numbers. Complex conjugation preserves
the field; the multiplicative group gives all branches of logarithms.
-/

section
noncomputable section

open TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

lemma wordIntegral_map {α β : Type*} {f : α → β} {w : α → ℝ → ℂ} {w' : β → ℝ → ℂ}
    (h : ∀ a, w' (f a) = w a) (l : List α) :
    wordIntegral w' (l.map f) = wordIntegral w l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext t
    simp only [List.map_cons, wordIntegral, h, ih]

section BaseChange
variable {K : Type} [Field K] [Algebra k K] {ι : K →+* ℂ}

lemma PiecewiseSmooth.extendTensor {c : ℝ → Sol (ι.comp (algebraMap k K)) A}
    (h : PiecewiseSmooth c) : PiecewiseSmooth (fun s => (c s).extendTensor) := by
  obtain ⟨hc,n,t,h₀,h₁,h⟩ := h
  refine ⟨Sol.tensorHomeomorph.symm.continuous.comp_continuousOn hc, n,t,h₀,h₁,
    fun i hi => ⟨(h i hi).1, fun x => ?_⟩⟩
  induction x with
  | zero => simp only [map_zero]; exact contDiffOn_const
  | tmul a b =>
    simp only [Sol.extendTensor_tmul]
    exact contDiffOn_const.mul ((h i hi).2 b)
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy

end BaseChange

lemma periods_subset : periods ⊆ periodField :=
  IntermediateField.subset_adjoin _ _

lemma wordIntegral_mem_periods [SmoothCurve k A] {ι : k →+* ℂ}
    {c : ℝ → Sol ι A} (hc : PiecewiseSmooth c)
    (h₀ : ∀ f, c 0 f ∈ qbar) (h₁ : ∀ f, c 1 f ∈ qbar) (l : List (List (A × A))) :
    wordIntegral (pullCoeff c) l 1 ∈ periods := by
  have hι (x : k) : ι x ∈ qbar := by
    rw [← (c 0).commutes]
    exact h₀ _
  let := (ι.codRestrict qbar hι).toAlgebra
  change ℝ → Sol ((algebraMap qbar ℂ).comp (algebraMap k qbar)) A at c
  let c' (s) : Sol (algebraMap qbar ℂ) (qbar ⊗[k] A) := (c s).extendTensor
  have hmem (s) (hs : ∀ f, c s f ∈ qbar) (x) : c' s x ∈ qbar := by
    induction x with
    | zero => simp only [c', map_zero]; exact zero_mem _
    | tmul a b =>
      dsimp [c']
      rw [Sol.extendTensor_tmul]
      exact mul_mem a.property (hs b)
    | add x y hx hy =>
      rw [map_add]
      exact add_mem hx hy
  let f (a : A × A) := ((1 : qbar) ⊗ₜ[k] a.1, (1 : qbar) ⊗ₜ[k] a.2)
  refine ⟨_, inferInstance, inferInstance, inferInstance, c', ?_, hmem 0 h₀, hmem 1 h₁,
    l.map (List.map f), ?_⟩
  · exact PiecewiseSmooth.extendTensor (c := c) hc
  · rw [wordIntegral_map (w := pullCoeff c)]
    · rfl
    intro e
    funext s
    simp [pullCoeff, f, c', Function.comp_def]

lemma qbar_subset_periodField : ↑qbar ⊆ (periodField : Set ℂ) := fun z hz =>
  periodField.algebraMap_mem ⟨z,hz⟩

open scoped ComplexConjugate

lemma PiecewiseSmooth.conjugate {ι : k →+* ℂ} {c : ℝ → Sol ι A} (hc : PiecewiseSmooth c) :
    PiecewiseSmooth (fun s => (c s).map conj) := by
  obtain ⟨hc,n,t,h₀,h₁,h⟩ := hc
  refine ⟨?_, n,t,h₀,h₁,
    fun i hi => ⟨(h i hi).1, fun a => Complex.conjCLE.contDiff.comp_contDiffOn ((h i hi).2 a)⟩⟩
  exact Continuous.comp_continuousOn
    ((Sol.continuous_iff (fun p => p.map conj)).mpr fun a =>
      Complex.continuous_conj.comp (Sol.continuous_apply a)) hc

private lemma deriv_conj' (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun s => conj (f s)) x = conj (deriv f x) :=
  DFunLike.congr_fun (Complex.conjCLE.comp_fderiv (f := f) (x := x)) (1 : ℝ)

lemma wordIntegral_conjugate {ι : k →+* ℂ} (c : ℝ → Sol ι A) (l : List (List (A×A))) (s : ℝ) :
    wordIntegral (pullCoeff (fun t => (c t).map conj)) l s =
      conj (wordIntegral (pullCoeff c) l s) := by
  induction l generalizing s with
  | nil => simp [wordIntegral]
  | cons a l ih =>
    have hp (t) : pullCoeff (fun u => (c u).map conj) a t = conj (pullCoeff c a t) := by
      simp [pullCoeff, deriv_conj', map_list_sum, Function.comp_def]
    simp only [wordIntegral, hp, ih, ← map_mul, intervalIntegral, integral_conj, map_sub]

private lemma conj_mem {z : ℂ} (hz : z ∈ qbar) : conj z ∈ qbar :=
  mem_algebraicClosure_iff.mpr <|
    IsAlgebraic.algHom (Complex.conjAe.toAlgHom.restrictScalars ℚ)
      (mem_algebraicClosure_iff.mp hz)

lemma conjugate_mem_periods {z : ℂ} (hz : z ∈ periods) : conj z ∈ periods := by
  obtain ⟨A,_,_,_,c,hc,h₀,h₁,l,rfl⟩ := hz
  rw [← wordIntegral_conjugate]
  exact wordIntegral_mem_periods hc.conjugate (fun a => conj_mem (h₀ a))
    (fun a => conj_mem (h₁ a)) l

lemma conj_mem_periodField {z : ℂ} (hz : z ∈ periodField) : conj z ∈ periodField := by
  induction hz using IntermediateField.adjoin_induction with
  | mem _ hz => exact periods_subset (conjugate_mem_periods hz)
  | algebraMap x => exact qbar_subset_periodField (conj_mem x.property)
  | add _ _ _ _ ih jh => rw [map_add]; exact add_mem ih jh
  | inv _ _ ih => rw [map_inv₀]; exact inv_mem ih
  | mul _ _ _ _ ih jh => rw [map_mul]; exact mul_mem ih jh

lemma PiecewiseSmooth.of_contDiff {ι : k →+* ℂ} {c : ℝ → Sol ι A}
    (hc : ∀ f, ContDiff ℝ 1 (fun s => c s f)) : PiecewiseSmooth c :=
  ⟨((Sol.continuous_iff c).mpr fun _ => (hc _).continuous).continuousOn,
   1,(fun n => n), Nat.cast_zero, Nat.cast_one,
   fun _ _ => ⟨Nat.cast_lt.mpr (Nat.lt_succ_self _), fun f => (hc f).contDiffOn⟩⟩

open Polynomial in
/-- Every logarithm of a nonzero algebraic number is already one of the
generating periods. -/
lemma log_mem_periods {z : ℂ} (hz : Complex.exp z ∈ qbar) : z ∈ periods := by
  let E (t : ℝ) := Complex.exp (↑t * z)
  let L : Line qbar := ⟨X,X_ne_zero⟩
  let ι := algebraMap qbar ℂ
  let c (t : ℝ) := L.eval ι (E t) (by
    change IsUnit (eval₂ ι (E t) X)
    rw [eval₂_X]; exact (Complex.exp_ne_zero _).isUnit)
  have ct (t) : c t L.t = E t := L.eval_t ..
  have hform (a : L.R) : ∃ (n : ℕ) (p : Polynomial qbar),
      ∀ t, c t a = p.eval₂ ι (E t) * ((E t)⁻¹) ^ n := by
    have : IsLocalization.Away L.d L.R :=
      (show ∀ M : Line qbar, IsLocalization.Away M.d M.R from fun _ => inferInstance) L
    obtain ⟨n,p,h⟩ := IsLocalization.Away.surj L.d a
    change a * L.t ^ n = _ at h
    refine ⟨n,p,fun t => ?_⟩
    rw [← ct t, ← L.sol_poly, ← h, map_mul, map_pow, ct,
      inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)), mul_one]
  have hc : PiecewiseSmooth c := by
    refine .of_contDiff fun a => ?_
    obtain ⟨n,p,h⟩ := hform a
    simp only [h]
    have hE : ContDiff ℝ 1 E :=
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
    refine ContDiff.mul ?_ ?_
    · clear h
      induction p using Polynomial.induction_on' with
      | add _ _ ih jh => simp only [eval₂_add]; exact ih.add jh
      | monomial n _ => simp only [eval₂_monomial]; exact contDiff_const.mul (hE.pow n)
    · simp only [E, ← Complex.exp_neg]
      exact ((Complex.ofRealCLM.contDiff.mul contDiff_const).neg.cexp).pow n
  have he (t) (ht : E t ∈ qbar) (a) : c t a ∈ qbar := by
    obtain ⟨n,p,h⟩ := hform a
    rw [h]
    refine mul_mem ?_ (pow_mem (inv_mem ht) n)
    clear h
    induction p using Polynomial.induction_on' with
    | add _ _ ih jh => rw [eval₂_add]; exact add_mem ih jh
    | monomial n b => rw [eval₂_monomial]; exact mul_mem b.property (pow_mem ht n)
  have ht : IsUnit L.t := L.d_unit
  let a : L.R := ↑(ht.unit⁻¹)
  have a_mul : a * L.t = 1 := ht.unit.inv_mul
  have hp (s : ℝ) : pullCoeff c [(a,L.t)] s = z := by
    have hd : HasDerivAt E (E s * z) s := by
      have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 s := by
        simpa using! (Complex.ofRealCLM.hasDerivAt (x := s))
      simpa using (h.mul_const z).cexp
    simp only [pullCoeff, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ct]
    rw [hd.deriv, ← mul_assoc, ← ct, ← map_mul, a_mul, map_one, one_mul]
  refine ⟨_,inferInstance,inferInstance,inferInstance,c,hc,
    he 0 (by simp [E]), he 1 (by simpa [E]), [[(a,L.t)]], ?_⟩
  simp [wordIntegral,hp]

lemma log_mem_periodField {z : ℂ} (hz : Complex.exp z ∈ qbar) : z ∈ periodField :=
  periods_subset (log_mem_periods hz)

lemma pi_mem_periodField : (Real.pi : ℂ) ∈ periodField := by
  have hi : Complex.I ∈ qbar :=
    mem_algebraicClosure_iff.mpr (IsIntegral.of_pow (n := 4) (by norm_num)
      (by rw [Complex.I_pow_four]; exact isIntegral_one) : IsIntegral ℚ Complex.I).isAlgebraic
  rw [← mul_div_cancel_right₀ (Real.pi : ℂ) Complex.I_ne_zero]
  refine div_mem (log_mem_periodField ?_) (qbar_subset_periodField hi)
  rw [Complex.exp_pi_mul_I]
  exact neg_mem (one_mem _)

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Approx_Combine
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharp approximation for periods: assembly

Apply the generic results to the period fields using the sharp
subspace theorem. Also work out the examples of π, iπ and π+i.
-/

section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

namespace Approx

theorem PeriodRank.assemblyStep (rank : RankCore) (iq : IQReal) : PeriodRank :=
  rank _ iq

theorem PeriodLists.assemblyStep (lists : ListsCore) (rank : PeriodRank) : PeriodLists :=
  lists _ rank

theorem PeriodRealLaw.assemblyStep (real : RealCore) (lists : PeriodLists) : PeriodRealLaw :=
  real _ lists

theorem PiPeriod.assemblyStep : PiPeriod := Curves.pi_mem_periodField

theorem PiHeadline.assemblyStep (real : PeriodRealLaw) (mem : PiPeriod)
    (ht : PiTranscendental) : PiHeadline :=
  RealLaw.headline real Real.pi mem ht

end Approx

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Approx_Results
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exponent results and the real polynomial law

Packages tools for working with the minimum and exponent conclusions of
`Approx.Defs`. Reduces real polynomial approximation (`RealLaw`) to
the list law. Also records elementary results on Koksma exponents, in
particular the lower bound on algebraic approximation from a lower bound
on polynomial approximation. Finally works out multivariate consequences
of the list law (real exponents) and the algebraic-extension result
(complex lower bounds).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx

open Filter Module Polynomial Arith

variable {α : Type} {P : α → Prop} {h e : α → ℝ} {w : ℝ} {d : ℕ}

lemma minResult (hf : FiniteLevels P h) (ha : HasMinAsymptotic P h e w) :
    MinResult P h e w where
  finite := hf
  asymptotic := ha
  ordinary := ha.ordinary hf
  uniform := ha.uniform
  ordinaryWeak := by rw [← ordinaryExponent_eq_weak hf]; exact ha.ordinary hf
  uniformWeak := by rw [← uniformExponent_eq_weak]; exact ha.uniform

/-- Transfer via a surjective parametrization. -/
lemma MinResult.image {β : Type} {Q : β → Prop} {h' e' : β → ℝ}
    (ha : MinResult P h e w) (f : α → β)
    (hf : ∀ x, P x → Q (f x) ∧ h' (f x) = h x ∧ e' (f x) = e x)
    (hs : ∀ y, Q y → ∃ x, P x ∧ f x = y) :
    MinResult Q h' e' w := by
  apply minResult
  · refine FiniteLevels.of_image ha.finite f (fun y hy ↦ ?_)
    obtain ⟨x,hx,rfl⟩ := hs y hy
    exact ⟨x,hx,(hf x hx).2.1.ge,rfl⟩
  · apply ha.asymptotic.transfer
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := hs y hy
      exact ⟨x,hx,(hf x hx).2.1.ge,(hf x hx).2.2.ge⟩
    · intro x hx
      obtain ⟨hq,hf,he⟩ := hf x hx
      exact ⟨_,hq,hf.le,he.le⟩

lemma polynomialApprox {z : ℂ} (ht : Transcendental ℚ z) (hw : 0 < w)
    (ha : HasMinAsymptotic (fun f : ℤ[X] ↦ f ≠ 0 ∧ f.natDegree ≤ d)
      supNorm (fun f ↦ ‖aeval z f‖) w) :
    PolynomialApprox z d w := by
  have hlevels := mahler_levels z d
  rw [mahlerCandidate_transcendental ht] at hlevels
  have hm := mahler_of_asymptotic (z := z) (d := d) hw
    (by rw [mahlerCandidate_transcendental ht]; exact ha)
  exact ⟨minResult hlevels ha,hm.1,hm.2⟩

/-! ## Koksma exponents -/

lemma transcendental_complex {x : ℝ} (ht : Transcendental ℚ x) :
    Transcendental ℚ (x : ℂ) :=
  mt (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp ht

/-! ## Rational rank -/

section

variable {ι κ K : Type} [Field K] [CharZero K]

lemma rationalRank_independent [Fintype ι] {y : ι → K} (h : LinearIndependent ℚ y) :
    rationalRank y = Fintype.card ι :=
  finrank_span_eq_card h

lemma rationalRank_le [Fintype ι] (y : ι → K) :
    rationalRank y ≤ Fintype.card ι :=
  finrank_range_le_card y

lemma rationalRank_le_of_range [Finite κ] {y : ι → K} {z : κ → K}
    (h : Set.range y ⊆ Set.range z) :
    rationalRank y ≤ rationalRank z := by
  have := FiniteDimensional.span_of_finite ℚ (Set.finite_range z)
  exact Submodule.finrank_mono (Submodule.span_mono h)

lemma powers_ne (x : K) (d : ℕ) : powers x d ≠ 0 :=
  fun h ↦ one_ne_zero (α := K) (by simpa [powers] using congrFun h 0)

lemma powers_mono (x : K) : Monotone (fun d ↦ rationalRank (powers x d)) := by
  intro d e h
  refine rationalRank_le_of_range ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i, by omega⟩,rfl⟩

lemma powers_independent {x : K} (ht : Transcendental ℚ x) (d : ℕ) :
    LinearIndependent ℚ (powers x d) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h : ofVec g = 0 := transcendental_iff_injective.mp ht (by
    rw [aeval_ofVec, map_zero]
    simpa only [Algebra.smul_def, powers] using hg)
  rw [ofVec_eq_zero] at h
  exact fun i ↦ congrFun h i

lemma powers_transcendental {x : K} (ht : Transcendental ℚ x) (d : ℕ) :
    rationalRank (powers x d) = d+1 := by
  rw [rationalRank_independent (powers_independent ht d), Fintype.card_fin]

lemma powers_irrational {x : ℝ} (hi : Irrational x) : rationalRank (powers x 1) = 2 := by
  have h : LinearIndependent ℚ (powers x 1) := by
    rw [linearIndependent_fin2]
    simp [powers, hi.ne_zero, Rat.smul_def]
    intro a ha
    apply hi.ne_rat a⁻¹
    rw [Rat.cast_inv]
    exact eq_inv_of_mul_eq_one_right ha
  rw [rationalRank_independent h, Fintype.card_fin]

lemma powers_pos {x : ℝ} (hi : Irrational x) (hd : 1 ≤ d) :
    0 < (rationalRank (powers x d) : ℝ) - 1 := by
  have h := powers_mono x hd
  dsimp only at h
  rw [powers_irrational hi] at h
  have : (2 : ℝ) ≤ rationalRank (powers x d) := by exact_mod_cast h
  linarith

omit [CharZero K] in
lemma combination_powers (x : K) (v : Vec d ℤ) :
    combination (powers x d) v = aeval x (ofVec v) := by
  rw [aeval_ofVec]; rfl

end

/-! ## Real polynomial law -/

namespace ListLaw

variable {E : IntermediateField ℚ ℝ} (law : ListLaw E) {x : ℝ}
include law

lemma powers_result (hx : x ∈ E) (d : ℕ) :
    MinResult (fun f : ℤ[X] ↦ aeval x f ≠ 0 ∧ f.natDegree ≤ d)
      supNorm (fun f ↦ |aeval x f|) (rationalRank (powers x d) - 1) := by
  have h := law.linear (powers x d) (powers_ne _ _) (fun _ ↦ pow_mem hx _)
  apply MinResult.image h ofVec
  · intro v hv
    rw [combination_powers] at hv ⊢
    exact ⟨⟨hv, natDegree_ofVec_le v⟩, supNorm_ofVec v, rfl⟩
  · rintro f ⟨hx,hd⟩
    exact ⟨toFn _ f, by rwa [combination_powers, ofVec_toFn hd], ofVec_toFn hd⟩

private lemma poly_asymptotic (hx : x ∈ E) (d : ℕ) :
    HasMinAsymptotic (mahlerCandidate x d) supNorm (mahlerError x)
      (rationalRank (powers x d) - 1) := by
  rw [mahlerCandidate_real, mahlerError_real]
  exact (law.powers_result hx d).asymptotic

lemma mahler (hx : x ∈ E) (hi : Irrational x) (hd : 1 ≤ d) :
    let v : ℝ := rationalRank (powers x d) - 1
    mahlerExponent x d = v ∧ mahlerUniformExponent x d = v :=
  mahler_of_asymptotic (powers_pos hi hd) (law.poly_asymptotic hx d)

lemma irrExp (hx : x ∈ E) (hi : Irrational x) : irrationalityExponent x = 2 := by
  rw [irrationalityExponent_eq_one_add, (law.mahler hx hi le_rfl).1, powers_irrational hi]
  norm_num

lemma poly (hx : x ∈ E) (ht : Transcendental ℚ x) (hd : 1 ≤ d) :
    PolynomialApprox x d d := by
  apply polynomialApprox (transcendental_complex ht) (Nat.cast_pos.mpr hd)
  have ha := law.poly_asymptotic hx d
  rw [mahlerCandidate_transcendental (transcendental_complex ht),
    powers_transcendental ht, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at ha
  exact ha

lemma headline (hx : x ∈ E) (ht : Transcendental ℚ x) : Headline x := by
  have hp := fun d ↦ law.poly (d := d) hx ht
  have hm : mahlerType x = 1 := mahlerType_eq_one_of_forall
    (fun d hd ↦ by simpa using (hp d hd).ordinary)
  refine ⟨ht,hp,?_,hm,law.irrExp hx ht.irrational,?_⟩
  · rw [IsSNumber, hm]; exact ⟨one_pos, EReal.coe_lt_top 1⟩
  intro d hd
  apply law.simultaneous _ (fun _ ↦ pow_mem hx _) d hd
  rw [← powers_transcendental ht d, rationalRank, rationalRank]
  apply congrArg (fun s ↦ finrank ℚ (Submodule.span ℚ s))
  apply Set.Subset.antisymm
  · rintro _ ⟨(_|i),rfl⟩
    · exact ⟨0, by simp [powers]⟩
    · exact ⟨i.succ,rfl⟩
  · rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact ⟨none, by simp [powers]⟩
    | succ i => exact ⟨some i,rfl⟩

end ListLaw

theorem RealCore.assemblyStep : RealCore :=
  fun _ law ↦ ⟨fun _ ↦ law.headline, fun _ ↦ law.irrExp⟩

/-! ## Multivariate polynomial approximation -/

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Greedy
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Optimal bases of local tests

Existence and properties of a greedy (maximum weight) basis, and
basic API for flags and linear maps respecting them (`Pulls`).
To compare costs via arbitrary linear combinations see also
`le_cost_of_mem_flag`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

variable {A : Tests K L V} {B : Tests K L W} {C : Tests K L X}
  {E : IntermediateField K L}

/-! ## Flags and filtered morphisms -/

lemma pre_injective (L : Type) [Field L] [Algebra K L] {f : V →ₗ[K] W}
    (hf : Surjective f) : Injective (pre L f) := by
  intro ℓ ℓ' h
  ext w
  obtain ⟨v, rfl⟩ := hf w
  exact DFunLike.congr_fun h v

lemma Spans.restrict (h : A.Spans) (U : Submodule K V) : (A.restrict U).Spans :=
  h.comp U.subtype_injective

lemma DefinedOver.comp (h : B.DefinedOver E) (f : V →ₗ[K] W) :
    (B.comp f).DefinedOver E := fun j x => h j (f x)

lemma DefinedOver.sub (h : A.DefinedOver E) [Finite J] (r : J → A.ι) :
    (A.sub r).DefinedOver E := fun j => h (r j)

lemma row_mem_flag_of_le {i : A.ι} {s : ℝ} (h : s ≤ A.wt i) :
    A.row i ∈ A.flag s :=
  Submodule.subset_span ⟨i,h,rfl⟩

lemma row_mem_flag (A : Tests K L V) (i) : A.row i ∈ A.flag (A.wt i) :=
  row_mem_flag_of_le le_rfl

lemma flag_le_iff {s : ℝ} {p : Submodule L (V →ₗ[K] L)} :
    A.flag s ≤ p ↔ ∀ i, s ≤ A.wt i → A.row i ∈ p := by
  constructor
  · exact fun h _ hi => h (row_mem_flag_of_le hi)
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi

lemma flag_antitone (A : Tests K L V) : Antitone A.flag :=
  fun _ _ h => flag_le_iff.mpr fun _ hi => row_mem_flag_of_le (h.trans hi)

lemma Spans.flag_eq_top (h : A.Spans) {s : ℝ} (hw : ∀ i, s ≤ A.wt i) :
    A.flag s = ⊤ := by
  apply top_unique
  calc
    _ = _ := h.symm
    _ ≤ _ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact row_mem_flag_of_le (hw i)

lemma Pulls.mem {f : V →ₗ[K] W} (h : A.Pulls B f) {s} {ℓ} (hℓ : ℓ ∈ B.flag s) :
    ℓ.comp f ∈ A.flag s := by
  have : B.flag s ≤ (A.flag s).comap (pre L f) :=
    flag_le_iff.mpr fun i hi => A.flag_antitone hi (h i)
  exact this hℓ

lemma Pulls.trans {f : V →ₗ[K] W} {g : W →ₗ[K] X} (h : A.Pulls B f) (k : B.Pulls C g) :
    A.Pulls C (g.comp f) :=
  fun i => h.mem (k i)

lemma Pulls.refl (A : Tests K L V) : A.Pulls A LinearMap.id :=
  fun i => A.row_mem_flag i

lemma pulls_comp (B : Tests K L W) (f : V →ₗ[K] W) : (B.comp f).Pulls B f :=
  fun i => (B.comp f).row_mem_flag i

lemma pulls_restrict (A : Tests K L V) (U : Submodule K V) : (A.restrict U).Pulls A U.subtype :=
  A.pulls_comp _

lemma pulls_sub (A : Tests K L V) [Finite J] (r : J → A.ι) :
    A.Pulls (A.sub r) LinearMap.id :=
  fun j => A.row_mem_flag (r j)

lemma Pulls.of_comp {f : V →ₗ[K] W} {g : W →ₗ[K] X} (h : A.Pulls C (g.comp f)) :
    A.Pulls (C.comp g) f :=
  fun i => h i

/-! ## Bases -/

lemma IsBasis.injective [Finite J] {r : J → A.ι} (h : A.IsBasis r) : Injective r :=
  fun _ _ h' => h.2.injective (congrArg A.row h')

lemma IsBasis.coe_basis [Finite J] {r : J → A.ι} (h : A.IsBasis r) :
    (h.basis : J → _) = A.row ∘ r := by
  simp [basis]

lemma IsBasis.basis_apply [Finite J] {r : J → A.ι} (h : A.IsBasis r) (j) :
    h.basis j = A.row (r j) :=
  congrFun h.coe_basis _

section
variable [FiniteDimensional K V]

lemma Optimal.reindex [Fintype J] {r : J → A.ι} (h : A.Optimal r)
    {I : Type} [Fintype I] (e : I ≃ J) : A.Optimal (r ∘ e) :=
  ⟨h.isBasis.reindex e, (e.sum_comp (A.wt ∘ r)).trans h.sum_eq⟩

omit [FiniteDimensional K V] in
private lemma candidates_finite (A : Tests K L V) :
    Set.Finite {b | ∃ r : Fin (finrank K V) → A.ι, A.IsBasis r ∧ ∑ i, A.wt (r i) = b} := by
  refine (Set.finite_range (fun r : Fin (finrank K V) → A.ι => ∑ i, A.wt (r i))).subset ?_
  rintro _ ⟨r, _, rfl⟩
  exact ⟨r,rfl⟩

lemma Spans.exists_optimal (h : A.Spans) :
    ∃ r : Fin (finrank K V) → A.ι, A.Optimal r := by
  obtain ⟨u,hu⟩ := h.exists_isBasis
  obtain ⟨r,hr,he⟩ := Set.Nonempty.csSup_mem (by exact ⟨_,u,hu,rfl⟩) A.candidates_finite
  exact ⟨r,hr,he⟩

lemma Spans.exists_optimal' (h : A.Spans) [Fintype J] (hc : Fintype.card J = finrank K V) :
    ∃ r : J → A.ι, A.Optimal r := by
  obtain ⟨_,hr⟩ := h.exists_optimal
  exact ⟨_,hr.reindex (Fintype.equivFinOfCardEq hc)⟩

lemma IsBasis.le_cost [Fintype J] {r : J → A.ι} (h : A.IsBasis r) :
    ∑ i, A.wt (r i) ≤ A.cost := by
  let e := (Fintype.equivFinOfCardEq h.card).symm
  exact le_csSup A.candidates_finite.bddAbove ⟨_, h.reindex e, e.sum_comp (A.wt ∘ r)⟩

lemma Spans.cost_eq_sum [Fintype A.ι] (h : A.Spans)
    (hc : Fintype.card A.ι = finrank K V) : A.cost = ∑ i, A.wt i := by
  obtain ⟨r,hr⟩ := h.exists_optimal' hc
  rw [← hr.sum_eq]
  exact (Equiv.ofBijective r
    ⟨hr.isBasis.injective, Finite.injective_iff_surjective.mp hr.isBasis.injective⟩).sum_comp A.wt

lemma Spans.cost_dim_zero (h : A.Spans) (hc : finrank K V = 0) : A.cost = 0 := by
  obtain ⟨r,hr⟩ := h.exists_optimal
  have : IsEmpty (Fin (finrank K V)) := by rw [hc]; infer_instance
  rw [← hr.sum_eq, Finset.univ_eq_empty, Finset.sum_empty]

/-! ## Exchange -/

omit [FiniteDimensional K V] in
lemma update_li [DecidableEq J] (b : Basis J K V) {x : V} {i : J}
    (hx : b.repr x i ≠ 0) : LinearIndependent K (update (b : J → V) i x) := by
  refine b.linearIndependent.update _ _ ⟨1, one_mem _, b.repr x, mem_nonZeroDivisors_of_ne_zero hx, ?_⟩
  rw [one_smul, b.linearCombination_repr]

variable [Fintype J]

lemma sum_apply_update {α : Type} [DecidableEq J] (f : α → ℝ) (g : J → α) (i : J) (x : α) :
    ∑ j, f (update g i x j) = f x - f (g i) + ∑ j, f (g j) := by
  change (∑ j, (f ∘ update g i x) j) = _
  rw [comp_update, Finset.sum_update_of_mem (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => f (g j)) (Finset.mem_univ i),
    ← Finset.erase_eq]
  rw [← add_assoc, sub_add_cancel]
  rfl

namespace Optimal

variable {r : J → A.ι}

/-- In the expansion of any row in a greedy basis, only terms of
at least that weight occur. -/
lemma wt_le (h : A.Optimal r) {i : J} {j : A.ι}
    (hc : h.isBasis.basis.repr (A.row j) i ≠ 0) : A.wt j ≤ A.wt (r i) := by
  classical
  have : A.IsBasis (update r i j) := by
    apply isBasis_of_li h.isBasis.card
    rw [comp_update, ← h.isBasis.coe_basis]
    exact update_li _ hc
  have hb := this.le_cost
  rw [sum_apply_update, h.sum_eq, add_le_iff_nonpos_left] at hb
  exact sub_nonpos.mp hb

lemma repr_eq_zero (h : A.Optimal r) {s : ℝ} {ℓ} (hℓ : ℓ ∈ A.flag s)
    {i : J} (hi : A.wt (r i) < s) : h.isBasis.basis.repr ℓ i = 0 := by
  have : A.flag s ≤ LinearMap.ker (h.isBasis.basis.coord i) := by
    refine flag_le_iff.mpr fun j hj => ?_
    change h.isBasis.basis.repr (A.row j) i = 0
    by_contra hc
    exact hi.not_ge (hj.trans (h.wt_le hc))
  exact this hℓ

/-- A greedy basis is filtered-equivalent to the entire family. -/
lemma pulls (h : A.Optimal r) : (A.sub r).Pulls A LinearMap.id := by
  intro j
  change A.row j ∈ _
  rw [← h.isBasis.basis.sum_repr (A.row j)]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : h.isBasis.basis.repr (A.row j) i = 0
  · rw [hi, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    rw [h.isBasis.basis_apply]
    exact row_mem_flag_of_le (A := A.sub r) (i := i) (h.wt_le hi)

end Optimal

lemma exists_perm_repr (b : Basis J K V) {x : J → V} (hli : LinearIndependent K x) :
    ∃ σ : Equiv.Perm J, ∀ i, b.repr (x i) (σ i) ≠ 0 := by
  classical
  have := (b.is_basis_iff_det.mp ⟨hli,
    hli.span_eq_top_of_card_eq_finrank' (finrank_eq_card_basis b).symm⟩).ne_zero
  rw [Basis.det_apply, Matrix.det_apply'] at this
  obtain ⟨σ,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
  exact ⟨σ,fun i => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) i (Finset.mem_univ _)⟩

lemma le_cost_of_mem_flag (h : A.Spans) {x : J → V →ₗ[K] L} {w : J → ℝ}
    (hc : Fintype.card J = finrank K V) (hli : LinearIndependent L x)
    (hw : ∀ i, x i ∈ A.flag (w i)) :
    ∑ i, w i ≤ A.cost := by
  obtain ⟨r,hr⟩ := h.exists_optimal' hc
  obtain ⟨σ,hσ⟩ := exists_perm_repr hr.isBasis.basis hli
  calc
    _ ≤ ∑ i, A.wt (r (σ i)) := by
      apply Finset.sum_le_sum
      intro i _
      exact le_of_not_gt fun hi => hσ i (hr.repr_eq_zero (hw i) hi)
    _ = A.cost := (Equiv.sum_comp σ (A.wt ∘ r)).trans hr.sum_eq

/-! ## Restriction and quotient inequalities -/

omit [FiniteDimensional K V] in
private lemma li_sum {I : Type} [Fintype I] {f : V →ₗ[K] W}
    {x : I → V} {y : J → V} (hx : LinearIndependent K (f ∘ x)) (hy : LinearIndependent K y)
    (h0 : ∀ j, f (y j) = 0) :
    LinearIndependent K (Sum.elim x y) := by
  rw [Fintype.linearIndependent_iff] at hx hy ⊢
  intro g h
  rw [Fintype.sum_sum_type] at h
  have h1 := congrArg f h
  simp only [map_add, map_sum, map_smul, Sum.elim_inr, h0, smul_zero, Finset.sum_const_zero, add_zero,
    map_zero] at h1
  have hi : ∀ i, g (.inl i) = 0 := hx _ h1
  simp only [hi, zero_smul, Finset.sum_const_zero, zero_add] at h
  rintro (i|j)
  · exact hi i
  · exact hy _ h j

variable [FiniteDimensional K W]

/-- Along a short exact sequence, if the quotient map respects
filtrations, restricted cost on kernel plus cost on quotient is at
most cost on total space. -/
lemma Pulls.cost_add_cost_le [FiniteDimensional K X]
    {f : V →ₗ[K] W} (h : A.Pulls B f) (hA : A.Spans) (hB : B.Spans)
    (hf : Surjective f)
    {g : X →ₗ[K] V} (hg : Injective g) (hgf : LinearMap.range g = LinearMap.ker f) :
    (A.comp g).cost + B.cost ≤ A.cost := by
  obtain ⟨r, hr⟩ := (hA.comp hg).exists_optimal
  obtain ⟨s, hs⟩ := hB.exists_optimal
  have he : _ = _ := Fintype.sum_sum_type
    (Sum.elim ((A.comp g).wt ∘ r) (B.wt ∘ s))
  simp only [Sum.elim_inl, Sum.elim_inr, comp_apply, hr.sum_eq, hs.sum_eq] at he
  rw [← he]
  refine le_cost_of_mem_flag
    (x := Sum.elim (A.row ∘ r) (pre L f ∘ B.row ∘ s)) hA ?_ ?_ ?_
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      ← f.finrank_range_add_finrank_ker, LinearMap.range_eq_top.mpr hf, finrank_top,
      ← hgf, LinearMap.finrank_range_of_inj hg, add_comm]
  · apply li_sum (f := pre L g)
    · exact hr.isBasis.2
    · exact hs.isBasis.2.map' _ (LinearMap.ker_eq_bot.mpr (pre_injective L hf))
    · intro j
      ext x
      have : f (g x) = 0 :=
        LinearMap.mem_ker.mp (hgf.le ⟨x,rfl⟩)
      change B.row (s j) (f (g x)) = 0
      rw [this,map_zero]
  · rintro (i|j)
    · exact A.row_mem_flag (r i)
    · exact h (s j)

lemma Pulls.cost_surjective {f : V →ₗ[K] W} (h : A.Pulls B f)
    (hA : A.Spans) (hB : B.Spans) (hf : Surjective f) :
    (A.restrict (LinearMap.ker f)).cost + B.cost ≤ A.cost :=
  h.cost_add_cost_le hA hB hf (Submodule.subtype_injective _) (Submodule.range_subtype _)

omit [FiniteDimensional K W] in
lemma Pulls.cost_ker_range {f : V →ₗ[K] W} (h : A.Pulls B f)
    (hA : A.Spans) (hB : B.Spans) :
    (A.restrict (LinearMap.ker f)).cost + (B.restrict (LinearMap.range f)).cost ≤ A.cost := by
  have h' : A.Pulls (B.restrict _) f.rangeRestrict := fun j => h j
  rw [← f.ker_rangeRestrict]
  exact h'.cost_surjective hA (hB.restrict _) (LinearMap.range_eq_top.mp f.range_rangeRestrict)

omit [FiniteDimensional K V] in
lemma Spans.cost_bot (hA : A.Spans) : (A.restrict ⊥).cost = 0 :=
  (hA.restrict _).cost_dim_zero (by simp)

lemma Pulls.cost_bijective {f : V →ₗ[K] W} (h : A.Pulls B f)
    (hA : A.Spans) (hB : B.Spans) (hf : Bijective f) : B.cost ≤ A.cost := by
  have h' := h.cost_surjective hA hB hf.2
  rwa [LinearMap.ker_eq_bot.mpr hf.1, hA.cost_bot, zero_add] at h'

lemma Pulls.cost_id {A' : Tests K L V} (h : A.Pulls A' LinearMap.id)
    (hA : A.Spans) (hB : A'.Spans) : A'.cost ≤ A.cost :=
  h.cost_bijective hA hB bijective_id

lemma Spans.cost_equiv (hB : B.Spans) (e : V ≃ₗ[K] W) :
    (B.comp e.toLinearMap).cost = B.cost := by
  have hA := hB.comp (f := e.toLinearMap) e.injective
  have h : B.Pulls (B.comp e.toLinearMap) e.symm.toLinearMap := by
    apply Pulls.of_comp
    simpa using Pulls.refl B
  exact le_antisymm (h.cost_bijective hB hA e.symm.bijective)
    ((B.pulls_comp _).cost_bijective hA hB e.bijective)

omit [FiniteDimensional K W] in
lemma Spans.cost_comp (hB : B.Spans) {f : V →ₗ[K] W} (hf : Injective f) :
    (B.comp f).cost = (B.restrict (LinearMap.range f)).cost :=
  (hB.restrict _).cost_equiv (LinearEquiv.ofInjective f hf)

lemma Spans.cost_top (hA : A.Spans) : (A.restrict ⊤).cost = A.cost :=
  hA.cost_equiv (Submodule.topEquiv)

end

/-! ## Coordinate API -/

lemma definedOver_basis [Fintype J] (b : Basis J K V) :
    A.DefinedOver E ↔ ∀ i j, A.row i (b j) ∈ E := by
  refine ⟨fun h i j => h i (b j), fun h i x => ?_⟩
  rw [← b.sum_repr x, map_sum]
  exact E.sum_mem fun j _ => by
    rw [map_smul, Algebra.smul_def]
    exact E.mul_mem (E.algebraMap_mem _) (h _ _)

variable [Finite d] [Finite J]

lemma matrix_ofMatrix (K : Type) [Field K] [Algebra K L] (M : Matrix J d L) (w : J → ℝ) :
    (ofMatrix K M w).matrix = M := by
  ext i j
  exact congrFun (((Pi.basisFun K d).constr L).symm_apply_apply (M i)) j

lemma ofMatrix_matrix (T : Tests K L (d → K)) :
    ofMatrix K T.matrix T.wt = T := by
  cases T with
  | mk I R w =>
    change mk I (fun j => ((Pi.basisFun K d).constr L)
      (((Pi.basisFun K d).constr L).symm (R j))) w = _
    simp only [LinearEquiv.apply_symm_apply]

lemma definedOver_matrix (T : Tests K L (d → K)) :
    T.DefinedOver E ↔ ∀ i j, T.matrix i j ∈ E := by
  let := Fintype.ofFinite d
  simp only [matrix_apply]
  exact definedOver_basis _

lemma ofMatrix_definedOver (M : Matrix J d L) (w : J → ℝ) :
    (ofMatrix K M w).DefinedOver E ↔ ∀ i j, M i j ∈ E := by
  rw [definedOver_matrix, matrix_ofMatrix]
  rfl

lemma ofMatrix_cost {d : Type} [Fintype d] (K : Type) [Field K] [Algebra K L] {M : Matrix d d L}
    (h : LinearIndependent L M.row) (w : d → ℝ) :
    (ofMatrix K M w).cost = ∑ i, w i := by
  let : Fintype (ofMatrix K M w).ι := inferInstanceAs (Fintype d)
  exact (ofMatrix_spans K h w).cost_eq_sum (finrank_fintype_fun_eq_card K).symm

variable (K L d)

lemma coords_definedOver (E : IntermediateField K L) : (coords K L d).DefinedOver E :=
  fun _ _ => E.algebraMap_mem _

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_RankBasics
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic rank identifications

Rank API and concatenation of rows; see also `Rank`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

/-! ## Extension to a basis -/


variable {A B : Tests K L V}

/-! ## Rank -/

lemma rank_eq_matrix [Fintype J] (A : Tests K L V) (b : Basis J K V) :
    A.rank = (Matrix.of fun i j => A.row i (b j)).rank := by
  let e := (b.constr (M' := L) L).symm
  rw [Matrix.rank_eq_finrank_span_row, rank, ← e.finrank_map_eq, Submodule.map_span, ← Set.range_comp]
  have : e.toLinearMap ∘ A.row = (Matrix.of fun i j => A.row i (b j)).row := by
    ext i j
    exact Basis.constr_symm_apply _ _ _ _
  rw [this]

lemma rank_eq_span_range (A : Tests K L V) [FiniteDimensional K V] :
    A.rank = finrank L (Submodule.span L (Set.range fun x i => A.row i x)) := by
  let b := finBasis K V
  let f := LinearMap.pi A.row
  rw [A.rank_eq_matrix b, Matrix.rank_eq_finrank_span_cols]
  change finrank L (Submodule.span L (Set.range (f ∘ b))) =
    finrank L (Submodule.span L (Set.range f))
  have h : Submodule.span L (Set.range (f ∘ b)) = Submodule.span L (Set.range f) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨_,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      rw [← b.sum_repr x, map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul, ← IsScalarTower.algebraMap_smul L]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  rw [h]

/-! ## Concatenation -/

lemma DefinedOver.append {E : IntermediateField K L} (ha : A.DefinedOver E) (hb : B.DefinedOver E) :
    (A.append B).DefinedOver E := by
  rintro (i|i)
  · exact ha i
  · exact hb i

lemma append_comp (A B : Tests K L V) (f : W →ₗ[K] V) :
    (A.append B).comp f = (A.comp f).append (B.comp f) := by
  unfold append comp
  congr 1
  funext i
  cases i <;> rfl

lemma append_restrict (A B : Tests K L V) (U : Submodule K V) :
    (A.append B).restrict U = (A.restrict U).append (B.restrict U) :=
  append_comp _ _ _

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Rank
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ranks and costs

Identifications of `Tests.rank` (dimension of span of rows)
with matrix rank and dimension of the span of the test-map range (in `RankBasics`).
The principal cost identity is `cost_append_uniform`. We also give
lower bounds via short independent families in the flag.

Finally, application to the common-rate box law (`CriticalBoxTheorem`)
via `IntegralBoxTheorem`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

variable {A B : Tests K L V}

/-! ## Short independent systems -/

variable [FiniteDimensional K V]

/-- The rank in a filtration step is the number of greedy basis elements
in that step. -/
lemma Optimal.finrank_flag [Fintype J] {r : J → A.ι} (h : A.Optimal r) (s : ℝ) :
    finrank L (A.flag s) = Fintype.card {i // s ≤ A.wt (r i)} := by
  let I := {i // s ≤ A.wt (r i)}
  let x := (A.row ∘ r) ∘ (Subtype.val : I → _)
  have hx : LinearIndependent L x := h.isBasis.2.comp _ Subtype.val_injective
  have he : A.flag s = Submodule.span L (Set.range x) := by
    apply le_antisymm
    · have h1 : A.flag s ≤ (A.sub r).flag s := fun _ hℓ => h.pulls.mem hℓ
      exact h1.trans (flag_le_iff.mpr fun i hi => Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,hi⟩,rfl⟩
      exact row_mem_flag_of_le hi
  rw [he, finrank_span_eq_card hx]

lemma Spans.cost_binary (h : A.Spans) {u : ℝ} (hu : 0 ≤ u)
    (hw : ∀ i, A.wt i = u ∨ A.wt i = 0) :
    A.cost = u * finrank L (A.flag u) := by
  obtain ⟨r,hr⟩ := h.exists_optimal
  rw [← hr.sum_eq, hr.finrank_flag,
    ← Fintype.sum_subtype_add_sum_subtype (fun i => u ≤ A.wt (r i))]
  have h1 : ∀ i : {i // u ≤ A.wt (r i)}, A.wt (r i) = u := by
    rintro ⟨i,hi⟩
    exact le_antisymm ((hw _).elim (fun e => e.le) (fun e => e.le.trans hu)) hi
  have h0 : ∀ i : {i // ¬ u ≤ A.wt (r i)}, A.wt (r i) = 0 := by
    rintro ⟨i,hi⟩
    exact (hw _).resolve_left (fun e => hi e.ge)
  simp_rw [h1,h0]
  simp [mul_comm]

lemma cost_append_uniform (hb : B.Spans) {u : ℝ} (hu : 0 ≤ u)
    (hw : ∀ i, A.wt i = u) (h0 : ∀ i, B.wt i = 0) :
    (A.append B).cost = u * A.rank := by
  have hbin : ∀ i, (A.append B).wt i = u ∨ (A.append B).wt i = 0 := by
    rintro (i|i)
    · exact .inl (hw i)
    · exact .inr (h0 i)
  rw [(hb.append_left A).cost_binary hu hbin]
  rcases hu.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  have : (A.append B).flag u = Submodule.span L (Set.range A.row) := by
    apply le_antisymm
    · apply flag_le_iff.mpr
      rintro (i|i) hi
      · exact Submodule.subset_span ⟨i,rfl⟩
      · exact (h.not_ge (hi.trans (h0 i).le)).elim
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact row_mem_flag_of_le (A := A.append B) (i := Sum.inl i) (hw i).ge
  rw [this]
  rfl

lemma cost_append_coords_uniform {d : Type} [Finite d] {A : Tests K L (d → K)}
    {u : ℝ} (hu : 0 ≤ u) (hw : ∀ i, A.wt i = u) (U : Submodule K (d → K)) :
    ((A.append (coords K L d)).restrict U).cost = u * (A.restrict U).rank := by
  rw [append_restrict]
  exact cost_append_uniform ((coords_spans K L d).restrict U) hu hw (fun _ => rfl)

end Tests

/-! ## Common-rate threshold and count -/

open Filter

namespace BoxData
variable {S : Finset Nat.Primes} {d : Type} [Fintype d]
variable {B : BoxData S d} {u : ℝ}

lemma cost_bot (B : BoxData S d) : B.cost ⊥ = 0 := by
  unfold cost
  rw [((Tests.coords_spans _ _ _).append_left _).cost_bot, zero_add]
  exact Finset.sum_eq_zero fun _ _ => ((Tests.coords_spans _ _ _).append_left _).cost_bot

omit [Fintype d] in
lemma cast_zero : cast (d := d) 0 = 0 := by ext; simp [cast]

omit [Fintype d] in
lemma cast_injective : Injective (cast (d := d)) :=
  fun _ _ h => funext fun i => Int.cast_injective (α := ℚ) (congrFun h i)

lemma zero_mem (B : BoxData S d) {H : ℝ} (hH : 0 ≤ H) (s e : ℝ) : 0 ∈ B.box H s e := by
  simp [box, cast_zero, Real.rpow_nonneg hH]

lemma box_mono (B : BoxData S d) {H : ℝ} (hH : 1 ≤ H) {s e s' e' : ℝ}
    (hs : s + e ≤ s' + e') (he : e ≤ e') : B.box H s e ⊆ B.box H s' e' := by
  rintro _ ⟨hx,hr,hp⟩
  exact ⟨hx.trans (Real.rpow_le_rpow_of_exponent_le hH hs),
    fun i => (hr i).trans (Real.rpow_le_rpow_of_exponent_le hH (by linarith)),
    fun p i => (hp p i).trans (Real.rpow_le_rpow_of_exponent_le hH (by linarith))⟩

lemma mono_relax (B : BoxData S d) {H : ℝ} (hH : 1 ≤ H) (s : ℝ) :
    Monotone (B.box H s) :=
  fun _ _ he => B.box_mono hH (by linarith) he

end BoxData

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Slopes
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Discrete convex polygons

A discrete maximum principle and slope calculus for the lower
polygon. `IsLowerPolygon.maximal` verifies that the polygon predicate
indeed means lower convex envelope.
Positive-part sum as support function. Some consequences
for box spans.

Also bounds for sums over index sets.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Finset

variable {γ β : ℕ → ℝ} {n k : ℕ} {s : ℝ}

/-! ## Ordinates -/

lemma ordinate_succ (γ : ℕ → ℝ) (i : ℕ) :
    ordinate γ (i+1) = ordinate γ i + γ i :=
  sum_range_succ _ _

lemma ordinate_eq_fin (γ : ℕ → ℝ) (k : ℕ) :
    ordinate γ k = ∑ i : Fin k, γ i :=
  (Fin.sum_univ_eq_sum_range γ k).symm

lemma ordinate_injective {n : ℕ}
    (h : ∀ k ≤ n, ordinate γ k = ordinate β k) {i : ℕ} (hi : i < n) : γ i = β i := by
  have hx := h (i+1) hi
  rwa [ordinate_succ, ordinate_succ, h i hi.le, add_right_inj] at hx


/-- The maximum vertical difference with a convex comparison
function occurs at a vertex. -/
lemma exists_vertex_max (γ : ℕ → ℝ) {f : ℕ → ℝ}
    (hf : MonotoneOn (fun i => f (i+1) - f i) (Set.Iio n)) :
    ∃ k, IsVertex n γ k ∧ ∀ i ≤ n, f i - ordinate γ i ≤ f k - ordinate γ k := by
  let g i := f i - ordinate γ i
  obtain ⟨j,hj,hmax⟩ := (range (n+1)).exists_max_image g ⟨0,by simp⟩
  let S := (range (n+1)).filter fun i => g i = g j
  have hS : S.Nonempty := ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
  let k := S.min' hS
  have hk : k ∈ S := min'_mem S hS
  obtain ⟨hkr,hg⟩ := mem_filter.mp hk
  have hle := mem_range.mp hkr
  have hmg (i) (hi : i ≤ n) : g i ≤ g k :=
    (hmax i (mem_range.mpr (by omega))).trans hg.ge
  refine ⟨k, ⟨by omega, ?_⟩, hmg⟩
  by_cases hz : k = 0
  · exact .inl hz
  right
  by_cases hn : k = n
  · exact .inl hn
  right
  have h0 : g (k-1) < g k := by
    refine lt_of_le_of_ne (hmg _ (by omega)) fun he => ?_
    have hm : k-1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),he.trans hg⟩
    have : k ≤ k-1 := S.min'_le _ hm
    omega
  have h1 := hmg (k+1) (by omega)
  have h2 : f (k-1+1) - f (k-1) ≤ f (k+1) - f k :=
    hf (show k-1 < n by omega) (show k < n by omega) (by omega)
  unfold g at h0 h1
  have hh := ordinate_succ γ (k-1)
  rw [show k-1+1 = k by omega] at hh h2
  rw [ordinate_succ] at h1
  linarith only [h0,h1,h2,hh]

lemma ordinate_le (hb : MonotoneOn β (Set.Iio n))
    (h : ∀ k, IsVertex n γ k → ordinate β k ≤ ordinate γ k) {i} (hi : i ≤ n) :
    ordinate β i ≤ ordinate γ i := by
  obtain ⟨k,hk,hm⟩ := exists_vertex_max γ (n := n) (f := ordinate β) (by
    simpa [ordinate_succ] using hb)
  exact sub_nonpos.mp ((hm i hi).trans (sub_nonpos.mpr (h k hk)))

/-! ## Slope thresholds -/

lemma numSlopesLE_le (n) (γ) (s) : numSlopesLE n γ s ≤ n := by
  unfold numSlopesLE
  exact (card_filter_le ..).trans (card_range _).le

lemma lt_numSlopesLE (h : MonotoneOn γ (Set.Iio n)) {i} :
    i < numSlopesLE n γ s ↔ i < n ∧ γ i ≤ s := by
  let S := (range n).filter (γ · ≤ s)
  constructor
  · intro hi
    have hi' := hi.trans_le (numSlopesLE_le ..)
    refine ⟨hi', le_of_not_gt (fun hgt => ?_)⟩
    have : S ⊆ range i := by
      intro j hj
      obtain ⟨hn,hj⟩ := mem_filter.mp hj
      exact mem_range.mpr (lt_of_not_ge fun hji =>
        hgt.not_ge ((h hi' (mem_range.mp hn) hji).trans hj))
    exact hi.not_ge ((card_le_card this).trans (card_range _).le)
  · rintro ⟨hi,hγ⟩
    have : range (i+1) ⊆ S := by
      intro j hj
      have hji : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hn := hji.trans_lt hi
      exact mem_filter.mpr ⟨mem_range.mpr hn, (h hn hi hji).trans hγ⟩
    exact (card_range _).ge.trans (card_le_card this)

lemma numSlopesLE_eq_iff (h : MonotoneOn γ (Set.Iio n)) (hk : k ≤ n) :
    numSlopesLE n γ s = k ↔ (∀ i < n, γ i ≤ s ↔ i < k) := by
  constructor
  · rintro rfl i hi
    rw [lt_numSlopesLE h, and_iff_right hi]
  · intro hi
    have he : (range n).filter (γ · ≤ s) = range k := by
      ext i
      simp only [mem_filter, mem_range]
      by_cases h' : i < n
      · exact (and_iff_right h').trans (hi i h')
      · exact iff_of_false (fun h'' => h' h''.1) (fun h'' => h' (h''.trans_le hk))
    rw [numSlopesLE, he, card_range]

lemma IsVertex.exists_cut (h : IsVertex n γ k) (hm : MonotoneOn γ (Set.Iio n)) :
    ∃ s, numSlopesLE n γ s = k := by
  obtain ⟨hk,hv⟩ := h
  by_cases hz : k = 0
  · subst k
    obtain ⟨s,hs⟩ := exists_lt (γ 0)
    exact ⟨s,(numSlopesLE_eq_iff hm hk).mpr fun i hi =>
      iff_of_false (hs.trans_le (hm ((Nat.zero_le i).trans_lt hi) hi (Nat.zero_le _))).not_ge
        (Nat.not_lt_zero _)⟩
  have hpos : k - 1 < n := by omega
  refine ⟨γ (k - 1),(numSlopesLE_eq_iff hm hk).mpr fun i hi => ?_⟩
  constructor
  · intro hi'
    by_contra! hk'
    have hkn := hk'.trans_lt hi
    exact ((hv.resolve_left hz).resolve_left hkn.ne).not_ge ((hm hkn hi hk').trans hi')
  · exact fun _ => hm hi hpos (by omega)

/-- Gap on the right of a threshold (including thresholds hitting slopes). -/
lemma gap_after (γ : ℕ → ℝ) (n : ℕ) (s : ℝ) :
    ∃ u, s < u ∧ ∀ i < n, s < γ i → u ≤ γ i := by
  let S := (range n).filter (fun i => s < γ i)
  by_cases h : S.Nonempty
  · obtain ⟨j,hj,hmin⟩ := S.exists_min_image γ h
    exact ⟨γ j,(mem_filter.mp hj).2, fun i hi hi' =>
      hmin i (mem_filter.mpr ⟨mem_range.mpr hi,hi'⟩)⟩
  · obtain ⟨u,hu⟩ := exists_gt s
    exact ⟨u,hu,fun i hi hi' => False.elim (h ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hi'⟩⟩)⟩

/-! ## Support function -/

private lemma threshold_sum (γ : ℕ → ℝ) (s : ℝ) (hk : k ≤ n) :
    s * k - ordinate γ k =
      ∑ i ∈ range n, if i < k then s - γ i else 0 := by
  have : (range n).filter (· < k) = range k := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [← sum_filter, this, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm]
  rfl

private lemma threshold_le (γ : ℕ → ℝ) (s : ℝ) (i k : ℕ) :
    (if i < k then s - γ i else 0) ≤ max (s - γ i) 0 := by
  split
  · exact le_max_left ..
  · exact le_max_right ..

lemma le_posSum (γ : ℕ → ℝ) (s : ℝ) (hk : k ≤ n) :
    s * k - ordinate γ k ≤ posSum γ n s := by
  rw [threshold_sum _ _ hk]
  exact sum_le_sum fun i _ => threshold_le ..

lemma eq_posSum_iff (hk : k ≤ n) :
    s * k - ordinate γ k = posSum γ n s ↔
      ∀ i < n, if i < k then γ i ≤ s else s ≤ γ i := by
  rw [threshold_sum _ _ hk, posSum, sum_eq_sum_iff_of_le (fun i _ => threshold_le ..)]
  simp only [mem_range]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  split <;> rw [eq_comm] <;> simp

lemma posSum_eq (h : MonotoneOn γ (Set.Iio n)) (s : ℝ) :
    posSum γ n s = s * numSlopesLE n γ s - ordinate γ (numSlopesLE n γ s) := by
  symm
  rw [eq_posSum_iff (numSlopesLE_le ..)]
  intro i hi
  split
  · exact ((lt_numSlopesLE h).mp ‹_›).2
  · exact le_of_not_ge fun hs => (by assumption : ¬ _) ((lt_numSlopesLE h).mpr ⟨hi,hs⟩)

section
open Module

variable {K d : Type} [Field K] [Fintype d] {c : Submodule K (d → K) → ℝ}
  {W U : Submodule K (d → K)}

lemma dim_le (W : Submodule K (d → K)) : finrank K W ≤ Fintype.card d :=
  W.finrank_le.trans (finrank_fintype_fun_eq_card K).le

lemma score_le_posSum (h : ordinate γ (finrank K W) ≤ c W) (s : ℝ) :
    score c s W ≤ posSum γ (Fintype.card d) s :=
  le_trans (sub_le_sub_left h _) (le_posSum _ _ (dim_le W))

lemma of_score_eq_posSum (h : ordinate γ (finrank K W) ≤ c W)
    (he : score c s W = posSum γ (Fintype.card d) s) :
    c W = ordinate γ (finrank K W) ∧
    (∀ i < finrank K W, γ i ≤ s) ∧
    (∀ i < Fintype.card d, finrank K W ≤ i → s ≤ γ i) := by
  have heq : c W = ordinate γ (finrank K W) := by
    unfold score at he
    linarith [le_posSum γ s (dim_le W)]
  rw [score, heq, eq_posSum_iff (dim_le W)] at he
  exact ⟨heq, fun i hi => by simpa [hi] using he i (hi.trans_le (dim_le W)),
    fun i hi hle => by simpa [hle.not_gt] using he i hi⟩

end

open Filter

namespace BoxData.Conclusions

variable {S : Finset Nat.Primes} {d : Type} [Fintype d] {B : BoxData S d}
  {W : Submodule ℚ (d → ℚ)}

/-- Every maximizing space is within the span from slightly expanded
infinity bounds (even after a small tightening of all bounds). -/
lemma span_of_max (h : B.Conclusions) (hw : ∀ U, score B.cost s U ≤ score B.cost s W)
    {r : ℝ} (hr : s < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H in atTop, W ≤ Submodule.span ℚ (cast '' B.box H r (-δ)) := by
  obtain ⟨_, _, hf, _⟩ := h.polygon
  obtain ⟨U,hU⟩ := hf s
  have hle := hU.greatest (le_antisymm (hU.le W) (hw U))
  obtain ⟨δ,hδ,he⟩ := hU.lower r (fun _ _ hi => hi.trans_lt hr)
  exact ⟨δ,hδ,he.mono fun _ hx => hle.trans hx⟩

end BoxData.Conclusions

/-! ## Sums over index sets -/

variable {d : Type} [Fintype d]

lemma sum_initialFinset (e : d ≃ Fin n) (γ : ℕ → ℝ) (hk : k ≤ n) :
    ∑ i ∈ initialFinset e k, γ (e i) = ordinate γ k := by
  unfold ordinate
  refine sum_bij (fun i _ => (e i).val)
    (fun _ hi => mem_range.mpr (mem_initialFinset.mp hi))
    (fun _ _ _ _ hij => e.injective (Fin.ext hij)) ?_ (fun _ _ => rfl)
  intro j hj
  have hj := mem_range.mp hj
  exact ⟨e.symm ⟨j,hj.trans_le hk⟩, by simpa, by simp⟩

lemma card_initialFinset (e : d ≃ Fin n) (hk : k ≤ n) :
    (initialFinset e k).card = k := by
  simpa [ordinate] using sum_initialFinset e (fun _ => 1) hk

lemma sum_gap_of_ne_initial (h : MonotoneOn γ (Set.Iio n)) (e : d ≃ Fin n)
    {I : Finset d} (hI : I.card = k) (hne : I ≠ initialFinset e k) :
    k < n ∧ ordinate γ k + (γ k - γ (k-1)) ≤ ∑ i ∈ I, γ (e i) := by
  classical
  let J := initialFinset e k
  have hk : k ≤ n := by simpa [hI, Fintype.card_congr e] using I.card_le_univ
  have he : I.card = J.card := hI.trans (card_initialFinset e hk).symm
  have hd : (I \ J).Nonempty := sdiff_nonempty.mpr fun hsub =>
    hne (eq_of_subset_of_card_le hsub he.ge)
  have hn : k < n := by
    obtain ⟨i,hi⟩ := hd
    exact lt_of_le_of_lt (not_lt.mp (mt mem_initialFinset.mpr (mem_sdiff.mp hi).2)) (e i).isLt
  have hp := Nat.sub_le k 1
  have hlo : ∑ _i ∈ I \ J, γ k ≤ ∑ i ∈ I \ J, γ (e i) :=
    sum_le_sum fun i hi => h hn (e i).isLt
      (not_lt.mp (mt mem_initialFinset.mpr (mem_sdiff.mp hi).2))
  have hhi : ∑ i ∈ J \ I, γ (e i) ≤ ∑ _i ∈ J \ I, γ (k-1) :=
    sum_le_sum fun i hi => h (e i).isLt (hp.trans_lt hn)
      (by have := mem_initialFinset.mp (mem_sdiff.mp hi).1; omega)
  refine ⟨hn, ?_⟩
  rw [← le_sub_iff_add_le', ← sum_initialFinset e γ hk, ← sum_sdiff_sub_sum_sdiff]
  refine le_trans ?_ (sub_le_sub hlo hhi)
  rw [sum_const, sum_const, ← card_sdiff_comm he, ← smul_sub, nsmul_eq_mul]
  have hc : 1 ≤ ((I \ J).card : ℝ) := by exact_mod_cast card_pos.mpr hd
  exact le_mul_of_one_le_left (sub_nonneg.mpr (h (hp.trans_lt hn) hn hp)) hc

lemma ordinate_le_sum (h : MonotoneOn γ (Set.Iio n)) (e : d ≃ Fin n)
    {I : Finset d} (hI : I.card = k) :
    ordinate γ k ≤ ∑ i ∈ I, γ (e i) := by
  by_cases he : I = initialFinset e k
  · have hk : k ≤ n := by simpa [hI, Fintype.card_congr e] using I.card_le_univ
    rw [he, sum_initialFinset _ _ hk]
  · obtain ⟨hk,hl⟩ := sum_gap_of_ne_initial h e hI he
    exact le_trans (le_add_of_nonneg_right
      (sub_nonneg.mpr (h ((Nat.sub_le k 1).trans_lt hk) hk (Nat.sub_le k 1)))) hl

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_QC_BaseChange
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semilinear scalar extension

`OAI.NumberTheory.Transcendence.IsBC σ f`: the module map `f` (even just given as a function)
exhibits base change along the ring hom `σ`.

This is a thin wrapper around the usual `IsBaseChange` condition, to ease
work with *varying* ring maps (e.g., to target stalks, different embeddings
of a number field, etc.). There is no need for an `Algebra` instance, nor
an action of the smaller ring on the target. Compositions, extensionality,
lifts, etc., work without mentioning tensor products or restricted scalars.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TensorProduct

universe u v w

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]

namespace IsBC

variable {σ : R →+* S} {f : M → N}

theorem span_range (h : IsBC σ f) :
    Submodule.span S (Set.range f) = ⊤ := by
  refine top_unique (fun y hy => ?_)
  clear hy
  induction y using h.induction with
  | smul s x => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  | add _ _ hu hv => exact Submodule.add_mem _ hu hv

/-- Check base change by the universal property against all S-modules in
a sufficiently large universe. -/
theorem of_lift_unique {S : Type u} [CommSemiring S] {σ : R →+* S}
    {M : Type v} [AddCommMonoid M] [Module R M]
    {N : Type w} [AddCommMonoid N] [Module S N] (f : M →ₛₗ[σ] N)
    (h : ∀ (P : Type (max u v w)) [AddCommMonoid P] [Module S P] (g : M →ₛₗ[σ] P),
      ∃! u : N →ₗ[S] P, ∀ x, u (f x) = g x) :
    IsBC σ f := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  let f' : M →ₗ[R] N := ⟨⟨f, map_add f⟩, f.map_smulₛₗ⟩
  change IsBC (algebraMap R S) f'
  apply IsBaseChange.isBC
  apply IsBaseChange.of_lift_unique
  intro P _ _ _ _ g
  let g' : M →ₛₗ[σ] P := ⟨⟨g, map_add g⟩, fun r x =>
    (g.map_smul r x).trans (IsScalarTower.algebraMap_smul S _ _).symm⟩
  obtain ⟨u, hu, huniq⟩ := h P g'
  exact ⟨u, LinearMap.ext hu, fun _ e => huniq _ (DFunLike.congr_fun e)⟩

theorem ringHom (σ : R →+* S) : IsBC σ σ := by
  let := σ.toAlgebra
  exact (IsBaseChange.linearMap R S).isBC

end IsBC

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_QC_BaseChangeRank
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dimension tests for scalar extension

Two more lemmas in the interface of `BaseChange`, used e.g. in paper 1
(de Rham comparison).
-/

namespace OAI.NumberTheory.Transcendence.IsBC

section Rank
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
    [StrongRankCondition R] [StrongRankCondition S]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]

/-- Scalar extension doesn't change the rank of a free module. -/
theorem finrank_eq [Module.Free R M] {σ : R →+* S} {f : M → N} (h : IsBC σ f) :
    Module.finrank S N = Module.finrank R M := by
  let := σ.toAlgebra
  obtain ⟨e, _⟩ := h.exists_equiv rfl
  rw [← e.finrank_eq, Module.finrank_baseChange]

end Rank

end OAI.NumberTheory.Transcendence.IsBC
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_QC_BaseChangeExact
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact sequences and scalar extension

Five lemma, cokernels and friends in terms of `IsBC`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IsBC

open Function TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S]
variable {M₁ M₂ M₃ M₄ M₅ : Type*} {N₁ N₂ N₃ N₄ N₅ : Type*}
variable [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup M₄] [AddCommGroup M₅]
variable [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃] [AddCommGroup N₄] [AddCommGroup N₅]
variable [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₄] [Module R M₅]
variable [Module S N₁] [Module S N₂] [Module S N₃] [Module S N₄] [Module S N₅]

variable {σ : R →+* S}

section Basis
variable {ι : Type*} {i : M₁ → N₁}

theorem pi [Finite ι] {M N : ι → Type*}
    [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module S (N j)]
    {f : ∀ j, M j → N j} (h : ∀ j, IsBC σ (f j)) :
    IsBC σ (fun (x : ∀ j, M j) j => f j (x j)) := by
  classical
  let := Fintype.ofFinite ι
  let := σ.toAlgebra
  have H : ∀ j, IsBC (algebraMap R S) (f j) := h
  apply of_equiv ((piRight R S S M).trans (LinearEquiv.piCongrRight (fun j => (H j).equiv)))
  intro x
  ext j
  simp [piRight_apply]

end Basis

end OAI.NumberTheory.Transcendence.IsBC
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_LinearAlgebra_SpanMap
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The span of an image

* `Submodule.spanMap`: send a submodule through a semilinear map and
  take the span. Like `map`, left adjoint to `comap`, but without
  surjectivity of the ring hom.
* In particular, extending scalars on subspaces under a
  `OAI.NumberTheory.Transcendence.IsBC` map.
-/

section
noncomputable section

namespace Submodule

variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
variable {M : Type*} [AddCommMonoid M] [Module R M]
variable {N : Type*} [AddCommMonoid N] [Module S N]
variable {P : Type*} [AddCommMonoid P] [Module T P]
variable {σ : R →+* S} {τ : S →+* T}

lemma gc_spanMap_comap (f : M →ₛₗ[σ] N) :
    GaloisConnection (spanMap f) (comap f) :=
  fun _ _ => spanMap_le_iff_le_comap

variable (f : M →ₛₗ[σ] N)

lemma spanMap_eq_map [RingHomSurjective σ] (p : Submodule R M) :
    p.spanMap f = p.map f :=
  eq_of_forall_ge_iff fun _ => by rw [spanMap_le_iff_le_comap, map_le_iff_le_comap]

@[simp]
lemma spanMap_bot : spanMap f ⊥ = ⊥ :=
  (gc_spanMap_comap f).l_bot

lemma spanMap_sup (p q : Submodule R M) :
    (p ⊔ q).spanMap f = p.spanMap f ⊔ q.spanMap f :=
  (gc_spanMap_comap f).l_sup

lemma spanMap_top :
    spanMap f ⊤ = span S (Set.range f) := by
  exact congrArg (span S) (Set.image_univ (f := f))

lemma spanMap_span_range {ι : Sort*} (v : ι → M) :
    (span R (Set.range v)).spanMap f = span S (Set.range (f ∘ v)) := by
  rw [spanMap_span, Set.range_comp]

lemma spanMap_spanMap {ρ : R →+* T} [RingHomCompTriple σ τ ρ] (g : N →ₛₗ[τ] P)
    (p : Submodule R M) :
    (p.spanMap f).spanMap g = p.spanMap (g.comp f) :=
  eq_of_forall_ge_iff fun _ => by
    rw [spanMap_le_iff_le_comap, spanMap_le_iff_le_comap, spanMap_le_iff_le_comap]
    rfl

variable {f}

lemma spanMap_map
    {M' : Type*} [AddCommMonoid M'] [Module R M']
    {N' : Type*} [AddCommMonoid N'] [Module S N']
    {g : M' →ₛₗ[σ] N'} {a : M →ₗ[R] M'} {a' : N →ₗ[S] N'}
    (hs : ∀ x, a' (f x) = g (a x)) (p : Submodule R M) :
    (p.map a).spanMap g = (p.spanMap f).map a' := by
  rw [← spanMap_eq_map, ← spanMap_eq_map a', spanMap_spanMap, spanMap_spanMap]
  rw [show a'.comp f = g.comp a from LinearMap.ext hs]

end Submodule

namespace OAI.NumberTheory.Transcendence.IsBC

open Function Submodule
open scoped TensorProduct

section

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable {M : Type*} [AddCommMonoid M] [Module R M]
variable {N : Type*} [AddCommMonoid N] [Module S N]
variable {σ : R →+* S} {f : M →ₛₗ[σ] N}

lemma spanMap_top (h : IsBC σ f) :
    Submodule.spanMap f ⊤ = ⊤ := by
  rw [Submodule.spanMap_top, h.span_range]

variable [Algebra R S] {f : M → N}

/-- Reconstruction from coefficient components (any sufficiently large
finite set of basis indices suffices). -/
lemma sum_extract (h : IsBC (algebraMap R S) f)
    {ι : Type*} (b : Module.Basis ι R S) (y : N) :
    ∃ t : Finset ι, ∀ u : Finset ι, t ⊆ u →
      (∑ i ∈ u, b i • f (h.extract (b.coord i) y)) = y := by
  classical
  induction y using h.induction with
  | smul s x =>
    refine ⟨(b.repr s).support, fun u hu => ?_⟩
    simp only [extract_smul_apply, h.map_smul, smul_smul, ← Algebra.commutes,
      ← Algebra.smul_def,
      ← Finset.sum_smul]
    have hs : (∑ i ∈ (b.repr s).support, (b.coord i s) • b i) = s :=
      b.linearCombination_repr s
    rw [← Finset.sum_subset hu, hs]
    intro i _ hi
    change (b.repr s i) • b i = 0
    rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
  | add y z ih jh =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t', ht'⟩ := jh
    refine ⟨t ∪ t', fun u hu => ?_⟩
    obtain ⟨h₁, h₂⟩ := Finset.union_subset_iff.mp hu
    simp only [_root_.map_add, h.map_add, smul_add, Finset.sum_add_distrib, ht u h₁, ht' u h₂]

lemma extract_natural (h : IsBC (algebraMap R S) f)
    {M' : Type*} [AddCommMonoid M'] [Module R M']
    {N' : Type*} [AddCommMonoid N'] [Module S N']
    {g : M' → N'} (h' : IsBC (algebraMap R S) g)
    {a : M →ₗ[R] M'} {a' : N →ₗ[S] N'} (hs : ∀ x, a' (f x) = g (a x))
    (l : S →ₗ[R] R) (y : N) :
    h'.extract l (a' y) = a (h.extract l y) := by
  induction y using h.induction with
  | smul s x => rw [_root_.map_smul, hs, extract_smul_apply, extract_smul_apply,
      _root_.map_smul]
  | add _ _ ih jh => simp only [_root_.map_add, ih, jh]

variable {f : M →ₛₗ[algebraMap R S] N}

lemma mem_spanMap_iff [Module.Free R S] (h : IsBC (algebraMap R S) f)
    {p : Submodule R M} {y : N} :
    y ∈ p.spanMap f ↔ ∀ l : S →ₗ[R] R, h.extract l y ∈ p := by
  refine ⟨fun hy => h.extract_mem hy, fun hx => ?_⟩
  obtain ⟨t, ht⟩ := h.sum_extract (Module.Free.chooseBasis R S) y
  rw [← ht t le_rfl]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (mem_spanMap_of_mem _ (hx _))

end

section

variable {K L : Type*} [Field K] [Field L]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable {N : Type*} [AddCommGroup N] [Module L N]
variable {σ : K →+* L} {f : M →ₛₗ[σ] N}

variable {M' : Type*} [AddCommGroup M'] [Module K M']
variable {N' : Type*} [AddCommGroup N'] [Module L N']
variable {g : M' →ₛₗ[σ] N'}
variable {a : M →ₗ[K] M'} {a' : N →ₗ[L] N'}

lemma spanMap_comap (h : IsBC σ f) (h' : IsBC σ g)
    (hs : ∀ x, a' (f x) = g (a x)) (p : Submodule K M') :
    (p.comap a).spanMap f = (p.spanMap g).comap a' := by
  let := σ.toAlgebra
  ext
  simp only [h.mem_spanMap_iff, h'.mem_spanMap_iff, mem_comap,
    h.extract_natural h' hs]

lemma spanMap_range (h : IsBC σ f)
    (hs : ∀ x, a' (f x) = g (a x)) :
    (LinearMap.range a).spanMap g = LinearMap.range a' := by
  rw [← Submodule.map_top, spanMap_map hs, h.spanMap_top, Submodule.map_top]

lemma spanMap_ker (h : IsBC σ f) (h' : IsBC σ g)
    (hs : ∀ x, a' (f x) = g (a x)) :
    (LinearMap.ker a).spanMap f = LinearMap.ker a' := by
  rw [← comap_bot, h.spanMap_comap h' hs, spanMap_bot, comap_bot]

lemma restrict_iff_spanMap (h : IsBC σ f) {p : Submodule K M} {q : Submodule L N}
    (hf : ∀ x ∈ p, f x ∈ q) :
    IsBC σ (f.restrict hf) ↔ p.spanMap f = q := by
  constructor
  · intro h'
    simpa only [range_subtype] using
      h'.spanMap_range (g := f) (a := p.subtype) (a' := q.subtype) (fun _ => rfl)
  rintro rfl
  obtain ⟨r, hr⟩ := LinearMap.exists_extend (LinearMap.id (R := K) (M := p))
  apply of_lift_unique
  intro P _ _ g
  let u := (h.lift (g.comp r)).comp (p.spanMap f).subtype
  have hu (x : p) : u (f.restrict hf x) = g x := by
    change h.lift (g.comp r) (f x) = _
    rw [lift_apply]
    change g ((r.comp p.subtype) x) = _
    rw [hr]
    rfl
  refine ⟨u, hu, fun v hv => ?_⟩
  ext ⟨x, hx⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    exact (hv ⟨x, hx⟩).trans (hu ⟨x, hx⟩).symm
  | zero => exact (_root_.map_zero v).trans (_root_.map_zero u).symm
  | add x y hx hy ih jh =>
    change v (⟨x, hx⟩ + ⟨y, hy⟩) = u (⟨x, hx⟩ + ⟨y, hy⟩)
    simp [ih, jh]
  | smul s x hx ih =>
    change v (s • ⟨x, hx⟩) = u (s • ⟨x, hx⟩)
    simp [ih]

lemma restrict_spanMap (h : IsBC σ f) (p : Submodule K M) :
    IsBC σ (f.restrict (p := p) (fun _ => mem_spanMap_of_mem f)) :=
  (h.restrict_iff_spanMap _).mpr rfl

end
end OAI.NumberTheory.Transcendence.IsBC
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Groups_VecSpan
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vector subspaces in coordinates and extension of scalars

`Groups.vecSpan σ S` extends a subspace via a field homomorphism.
We use column vectors to go with the matrix API.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open Function (Injective)

variable {n m : Type*}
variable {K L F : Type*} [Field K] [Field L] [Field F]
variable (σ : K →+* L) (τ : L →+* F)

lemma vecMap_mulVec [Fintype n] (A : Matrix m n K) (v : n → K) :
    vecMap σ (A *ᵥ v) = A.map σ *ᵥ vecMap σ v :=
  funext (σ.map_mulVec A v)

lemma vecMap_single [DecidableEq n] (i : n) (x : K) :
    vecMap σ (Pi.single i x) = Pi.single i (σ x) := by
  ext j
  simp [Pi.single_apply, apply_ite σ]

lemma isBC_vecMap [Finite n] : IsBC σ (vecMap (n := n) σ) :=
  IsBC.pi fun _ => IsBC.ringHom σ

lemma gc_vecSpan_vecLift :
    GaloisConnection (vecSpan (n := n) σ) (vecLift σ) :=
  Submodule.gc_spanMap_comap _

lemma vecSpan_mono : Monotone (vecSpan (n := n) σ) :=
  (gc_vecSpan_vecLift σ).monotone_l

variable (S : Submodule K (n → K)) (T : Submodule L (n → L))

lemma vecSpan_le_iff : vecSpan σ S ≤ T ↔ ∀ v ∈ S, vecMap σ v ∈ T := by
  rw [gc_vecSpan_vecLift σ]
  exact ⟨fun h _ hx => h hx, fun h _ => h _⟩

@[simp]
lemma vecSpan_bot : vecSpan (n := n) σ ⊥ = ⊥ :=
  Submodule.spanMap_bot _

lemma vecSpan_sup (S' : Submodule K (n → K)) :
    vecSpan σ (S ⊔ S') = vecSpan σ S ⊔ vecSpan σ S' :=
  Submodule.spanMap_sup ..

lemma vecSpan_span_range {ι : Type*} (v : ι → n → K) :
    vecSpan σ (Submodule.span K (Set.range v)) =
      Submodule.span L (Set.range (fun i => vecMap σ (v i))) :=
  Submodule.spanMap_span_range ..

section

variable [Finite n]

@[simp]
lemma vecSpan_top : vecSpan (n := n) σ ⊤ = ⊤ :=
  (isBC_vecMap σ).spanMap_top

lemma isBC_vecSpan :
    IsBC σ (fun v : S =>
      (⟨vecMap σ v, mem_vecSpan_of_mem _ v.prop⟩ : vecSpan σ S)) :=
  (isBC_vecMap σ).restrict_spanMap S

lemma finrank_vecSpan : Module.finrank L (vecSpan σ S) = Module.finrank K S :=
  (isBC_vecSpan σ S).finrank_eq

end

/-! ## Interaction with matrices -/

variable [Fintype n] (A : Matrix m n K)

lemma vecSpan_ker [Finite m] :
    vecSpan σ (LinearMap.ker A.mulVecLin) = LinearMap.ker (A.map σ).mulVecLin :=
  (isBC_vecMap σ).spanMap_ker (isBC_vecMap σ) (fun x => (vecMap_mulVec σ A x).symm)

end OAI.NumberTheory.Transcendence.Groups
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_Rank
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared matrix rank lemmas

* Detection of rank by minors
* Invariance by field extension
* Sylvester's rank inequality

`det_submatrix_ne_zero_iff` adapts and generalizes code from
OAI/Computability/VPVNP/RankMinors.lean (OpenAI; Apache-2.0; see LICENSE).
`finrank_map_add_finrank_inf_ker` adapts code from
OAI/Computability/RationalHitting/LaurentReduction.lean (same license).
-/

section

namespace Matrix

variable {K L : Type*} [Field K] [Field L]
variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype q]

open Set in
/-- At the rank of the matrix, the nonzero minors are precisely the pairs of
independent row and column selections. -/
theorem det_submatrix_ne_zero_iff [DecidableEq q] (M : Matrix m n K)
    (hq : M.rank = Fintype.card q) (rows : q → m) (cols : q → n) :
    (M.submatrix rows cols).det ≠ 0 ↔
      LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols) := by
  let restrict := LinearMap.funLeft K K cols
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
      LinearIndependent.of_comp (LinearMap.funLeft K K rows)
        (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
  · rintro ⟨hrows, hcols⟩
    -- The selected rows span the whole row space before restriction to the columns.
    have hspan : Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (range_comp_subset_range ..)
      · rw [← M.rank_eq_finrank_span_row, hq]
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
    -- Restricting both equal spaces to the selected columns preserves equality.
    have hrank : (M.submatrix rows cols).rank = (M.submatrix id cols).rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      have hs := congrArg (Submodule.map restrict) hspan
      rw [Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] at hs
      exact congrArg (fun S : Submodule K (q → K) => Module.finrank K S) hs
    have hfull : (M.submatrix rows cols).rank = Fintype.card q := by
      rw [hrank, Matrix.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
    have h : LinearIndependent K (M.submatrix rows cols).row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero

lemma exists_independent_rows (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ m, LinearIndependent K (M.row ∘ f) := by
  classical
  obtain ⟨ι, s, hs, hs', hi⟩ := exists_linearIndependent' K M.row
  let := Fintype.ofInjective s hs
  replace h : Fintype.card q ≤ Fintype.card ι := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi, Set.finrank, hs',
      ← M.rank_eq_finrank_span_row]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨e.trans ⟨s, hs⟩, hi.comp _ e.injective⟩

lemma exists_independent_cols (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ n, LinearIndependent K (M.col ∘ f) :=
  M.transpose.exists_independent_rows (by simpa using h)

lemma exists_submatrix_det_ne_zero [DecidableEq q] (M : Matrix m n K)
    (h : Fintype.card q ≤ M.rank) :
    ∃ (f : q ↪ m) (g : q ↪ n), (M.submatrix f g).det ≠ 0 := by
  obtain ⟨f, hf⟩ := M.exists_independent_rows h
  let N := M.submatrix f id
  have hN : N.rank = Fintype.card q := N.rank_eq_finrank_span_row.trans
    (linearIndependent_iff_card_eq_finrank_span.mp hf).symm
  obtain ⟨g, hg⟩ := N.exists_independent_cols hN.ge
  exact ⟨f, g, (N.det_submatrix_ne_zero_iff hN id g).mpr ⟨hf, hg⟩⟩

omit [Fintype m] in
lemma le_rank_of_submatrix_det_ne_zero [DecidableEq q] {M : Matrix m n K}
    {f : q → m} {g : q → n} (h : (M.submatrix f g).det ≠ 0) :
    Fintype.card q ≤ M.rank := by
  rw [← rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))]
  exact M.rank_submatrix_le _ _

/-- Detection of rank by (all) minors. -/
theorem le_rank_iff_minor (M : Matrix m n K) (r : ℕ) :
    r ≤ M.rank ↔ ∃ (f : Fin r → m) (g : Fin r → n), (M.submatrix f g).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨f, g, h⟩ := M.exists_submatrix_det_ne_zero
      (show Fintype.card (Fin r) ≤ M.rank by simpa using h)
    exact ⟨_, _, h⟩
  · rintro ⟨f, g, h⟩
    simpa only [Fintype.card_fin] using le_rank_of_submatrix_det_ne_zero h

/-- Rank is invariant by field extension. -/
theorem rank_map (M : Matrix m n K) (j : K →+* L) :
    (M.map j).rank = M.rank := by
  have eqv (r : ℕ) : r ≤ (M.map j).rank ↔ r ≤ M.rank := by
    rw [le_rank_iff_minor, le_rank_iff_minor]
    apply exists_congr
    intro f
    apply exists_congr
    intro g
    rw [← j.injective.ne_iff, map_zero, j.map_det]
    rfl
  exact le_antisymm ((eqv _).mp le_rfl) ((eqv _).mpr le_rfl)

end Matrix

open Module in
lemma LinearMap.finrank_map_add_finrank_inf_ker {L : Type*} [Field L] {V W : Type*}
    [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    (f : V →ₗ[L] W) (U : Submodule L V) [FiniteDimensional L U] :
    finrank L (U.map f) + finrank L ↥(U ⊓ f.ker) = finrank L U := by
  have hr : (f.domRestrict U).range = U.map f := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hk : ((f.domRestrict U).ker).map U.subtype = U ⊓ f.ker := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
    · rintro ⟨hx, hf⟩; exact ⟨⟨x, hx⟩, hf, rfl⟩
  have hd := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [hr, ← Submodule.finrank_map_subtype_eq U, hk] at hd
  exact hd
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Approx_Rank
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The rank theorem

Includes `critical_span`, the stronger supply of small vectors needed to
obtain complex approximation by algebraic numbers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx

open Groups Module Filter

namespace Rank

/-! ## Elementary facts about ranks -/

variable {m n : Type} [Fintype n] (A : Matrix m n ℝ)
variable {W : Submodule ℚ (n → ℚ)}

local notation "σ" => algebraMap ℚ ℝ

lemma applyQ_eq (x : n → ℚ) : applyQ A x = A.mulVec (vecMap σ x) := rfl

lemma applyQ_cast (x : n → ℤ) : applyQ A (BoxData.cast x) = value A x := by
  rw [applyQ_eq, value]
  refine congrArg A.mulVec ?_
  ext
  simp [vecMap_apply, BoxData.cast]

lemma mem_kernel {x : n → ℚ} : x ∈ kernel A ↔ applyQ A x = 0 := Iff.rfl

lemma kernel_lt_top (hA : A ≠ 0) : kernel A < ⊤ := by
  classical
  refine lt_top_iff_ne_top.mpr fun h ↦ hA (Matrix.ext fun i j ↦ ?_)
  have hx := (mem_kernel A (x := Pi.single j 1)).mp (by rw [h]; trivial)
  rw [applyQ_eq, vecMap_single, map_one] at hx
  simpa using congrFun hx i

lemma rank_map (W) : rank A W = finrank ℝ ((vecSpan σ W).map A.mulVecLin) := by
  change _ = finrank ℝ ((Submodule.span ℝ (vecMap σ '' W)).map A.mulVecLin)
  rw [Submodule.map_span, Set.image_image]
  rfl

lemma vecSpan_le_kernel :
    vecSpan σ W ≤ A.mulVecLin.ker ↔ W ≤ kernel A := by
  rw [vecSpan_le_iff]
  exact ⟨fun h x hx ↦ h x hx, fun h x hx ↦ h hx⟩

lemma map_bot : (vecSpan σ W).map A.mulVecLin = ⊥ ↔ W ≤ kernel A := by
  rw [← vecSpan_le_kernel, ← le_bot_iff, Submodule.map_le_iff_le_comap]
  rfl

lemma rank_zero : rank A W = 0 ↔ W ≤ kernel A := by
  rw [rank_map, Submodule.finrank_eq_zero, map_bot]

lemma rank_pos (h : kernel A < W) : 0 < rank A W :=
  Nat.pos_of_ne_zero fun e ↦ h.not_ge ((rank_zero A).mp e)

lemma rank_sup (W) : rank A (kernel A ⊔ W) = rank A W := by
  rw [rank_map, rank_map, vecSpan_sup, Submodule.map_sup,
    (map_bot A).mpr le_rfl, bot_sup_eq]

lemma add_nullity (W) :
    rank A W + finrank ℝ ↥(vecSpan σ W ⊓ A.mulVecLin.ker) = finrank ℚ W := by
  rw [rank_map, LinearMap.finrank_map_add_finrank_inf_ker, finrank_vecSpan]

lemma rank_le [Fintype m] (W) : rank A W ≤ Fintype.card m :=
  (Submodule.finrank_le _).trans (finrank_fintype_fun_eq_card ..).le

lemma rank_add_kernel_le (h : kernel A ≤ W) :
    rank A W + finrank ℚ (kernel A) ≤ finrank ℚ W := by
  rw [← add_nullity A W, ← finrank_vecSpan σ (kernel A)]
  exact Nat.add_le_add le_rfl (Submodule.finrank_mono
    (le_inf (vecSpan_mono _ h) ((vecSpan_le_kernel A).mpr le_rfl)))

lemma ratio_le (h : kernel A < W) {w : ℝ} :
    ratio A W ≤ w ↔
      (finrank ℚ W : ℝ) - finrank ℚ (kernel A) ≤ (1 + w) * rank A W := by
  have hp : 0 < (rank A W : ℝ) := by exact_mod_cast rank_pos A h
  rw [ratio, sub_le_iff_le_add', div_le_iff₀ hp]

lemma ratio_eq (h : kernel A < W) {w : ℝ} :
    ratio A W = w ↔
      (finrank ℚ W : ℝ) - finrank ℚ (kernel A) = (1 + w) * rank A W := by
  have hp : 0 < (rank A W : ℝ) := by exact_mod_cast rank_pos A h
  rw [ratio, sub_eq_iff_eq_add', div_eq_iff hp.ne']

variable [Fintype m]

lemma finite_ratios : (ratios A).Finite := by
  let f (p : ℕ × ℕ) := ((p.1 : ℝ) - finrank ℚ (kernel A)) / p.2 - 1
  refine (((Set.finite_Iic (finrank ℚ (n → ℚ))).prod
    (Set.finite_Iic (Fintype.card m))).image f).subset ?_
  rintro _ ⟨W,-,rfl⟩
  exact ⟨⟨_,_⟩,⟨W.finrank_le,rank_le A W⟩,rfl⟩

lemma greatest (hA : A ≠ 0) : IsGreatest (ratios A) (exponent A) :=
  ⟨Set.Nonempty.csSup_mem ⟨_, ⊤, kernel_lt_top A hA, rfl⟩ (finite_ratios A),
    fun _ h ↦ le_csSup (finite_ratios A).bddAbove h⟩

lemma exponent_nonneg (hA : A ≠ 0) : 0 ≤ exponent A := by
  obtain ⟨W,h,he⟩ := (greatest A hA).1
  have hu := rank_add_kernel_le A h.le
  have hp := rank_pos A h
  rify at hu hp
  rw [he, ratio, sub_nonneg, le_div_iff₀ hp]
  linarith

lemma ratio_le_exponent (h : kernel A < W) : ratio A W ≤ exponent A :=
  le_csSup (finite_ratios A).bddAbove ⟨W,h,rfl⟩

lemma exponent_le (hA : A ≠ 0) {w : ℝ}
    (h : ∀ W, kernel A < W →
      (finrank ℚ W : ℝ) - finrank ℚ (kernel A) ≤ (1 + w) * rank A W) :
    exponent A ≤ w := by
  obtain ⟨W,hW,he⟩ := (greatest A hA).1
  exact he.le.trans ((ratio_le A hW).mpr (h W hW))

lemma dim_le (W : Submodule ℚ (n → ℚ)) :
    (finrank ℚ W : ℝ) - finrank ℚ (kernel A) ≤ (1 + exponent A) * rank A W := by
  by_cases h : W ≤ kernel A
  · rw [(rank_zero A).mpr h, Nat.cast_zero, mul_zero, sub_nonpos]
    exact_mod_cast Submodule.finrank_mono h
  have hlt : kernel A < kernel A ⊔ W := lt_of_le_not_ge le_sup_left fun e ↦ h (le_sup_right.trans e)
  rw [← rank_sup]
  refine le_trans ?_ ((ratio_le A hlt).mp (ratio_le_exponent A hlt))
  gcongr
  exact Submodule.finrank_mono le_sup_right

lemma kernel_eq_of_zero (h : exponent A = 0) :
    vecSpan σ (kernel A) = A.mulVecLin.ker := by
  refine Submodule.eq_of_le_of_finrank_le ((vecSpan_le_kernel A).mpr le_rfl) ?_
  rw [finrank_vecSpan]
  have he := add_nullity A ⊤
  rw [vecSpan_top, top_inf_eq] at he
  have hd := dim_le A ⊤
  rw [h, add_zero, one_mul, sub_le_iff_le_add] at hd
  norm_cast at hd
  omega

/-! ## Discreteness -/

lemma clear_matrix {i j : Type} [Finite i] [Finite j] (M : Matrix i j ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ N : Matrix i j ℤ, N.map (algebraMap ℤ ℚ) = (d : ℚ) • M := by
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun ij : i × j ↦ M ij.1 ij.2)
  choose N hN using h
  refine ⟨d, nonZeroDivisors.ne_zero d.prop, Matrix.of fun i j ↦ N (i,j), ?_⟩
  exact Matrix.ext fun i j ↦ (hN (i,j)).trans (by rw [zsmul_eq_mul]; rfl)

lemma exists_int_matrix (W : Submodule ℚ (n → ℚ)) :
    ∃ N : Matrix n n ℤ, (N.map (algebraMap ℤ ℝ)).mulVecLin.ker = vecSpan σ W := by
  classical
  obtain ⟨U,h⟩ := W.exists_isCompl
  obtain ⟨d,hd,N,hN⟩ := clear_matrix (LinearMap.toMatrix' (U.projection W h.symm))
  refine ⟨N,?_⟩
  rw [IsScalarTower.algebraMap_eq ℤ ℚ ℝ, RingHom.coe_comp, ← Matrix.map_map, ← vecSpan_ker, hN]
  congr 1
  change ((Matrix.toLin') _).ker = W
  rw [map_smul, Matrix.toLin'_toMatrix', LinearMap.ker_smul _ _ (by exact_mod_cast hd),
    Submodule.ker_projection]

lemma discrete (h : exponent A = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, value A x ≠ 0 → c ≤ ‖value A x‖ := by
  obtain ⟨N,hN⟩ := exists_int_matrix (kernel A)
  rw [kernel_eq_of_zero A h] at hN
  let f := A.mulVecLin
  let g := (N.map (algebraMap ℤ ℝ)).mulVecLin
  let l := (f.ker.liftQ g hN.ge).comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨c,hc,hl⟩ := Metric.continuous_iff.mp l.continuous_of_finiteDimensional 0 1 one_pos
  refine ⟨c,hc,?_⟩
  intro x hx
  let y := fun i ↦ (x i : ℝ)
  by_contra! hxy
  specialize hl _ (show dist (f.quotKerEquivRange (f.ker.mkQ y)) 0 < c by rwa [dist_zero_right])
  rw [map_zero, dist_zero_right, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] at hl
  change ‖g y‖ < 1 at hl
  refine hx (show y ∈ f.ker from hN.le (show y ∈ g.ker from ?_))
  ext i
  have he : g y i = N.mulVec x i := by
    simp [g, y, Matrix.mulVec, dotProduct]
  have hlt := (norm_le_pi_norm (g y) i).trans_lt hl
  rw [he, Real.norm_eq_abs] at hlt
  norm_cast at hlt
  rw [abs_lt] at hlt
  rw [he, show N.mulVec x i = 0 by omega, Int.cast_zero, Pi.zero_apply]

/-! ## Boxes -/

variable {u : ℝ}

lemma cost (hu : 0 ≤ u) (W : Submodule ℚ (n → ℚ)) :
    (data A u).cost W = u * rank A W := by
  rw [BoxData.cost, Fintype.sum_empty, add_zero,
    Tests.cost_append_coords_uniform hu (fun _ ↦ rfl), Tests.rank_eq_span_range]
  change u * (finrank ℝ (Submodule.span ℝ (Set.range fun x : W ↦ applyQ A x))) = _
  rw [rank, Set.image_eq_range]
  rfl

lemma points {H s : ℝ} (hH : 0 ≤ H) (x) :
    x ∈ (data A u).box H s 0 ↔ ‖x‖ ≤ H ^ s ∧ ‖value A x‖ ≤ H ^ (s - u) := by
  rw [← applyQ_cast, pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hH (s-u))]
  simp only [BoxData.box, Set.mem_ofPred_eq, add_zero, IsEmpty.forall_iff, and_true]
  rfl

lemma conclusions (hb : IntegralBoxTheorem) {E : IntermediateField ℚ ℝ} (hE : ArchProperty E)
    (ha : ∀ i j, A i j ∈ E) (u : ℝ) : (data A u).Conclusions := by
  refine hb hE ⟨fun i x ↦ ?_,fun p ↦ isEmptyElim p⟩
  change applyQ A x i ∈ E
  rw [applyQ_eq]
  exact E.sum_mem fun j _ ↦ E.mul_mem (ha i j) (E.algebraMap_mem _)

variable (hA : A ≠ 0) (hc : ∀ u, (data A u).Conclusions)
include hA hc

lemma no_small {t : ℝ} (ht : exponent A < t) :
    ∀ᶠ H : ℝ in atTop, ∀ x, value A x ≠ 0 → ‖x‖ ≤ H → H ^ (-t) ≤ ‖value A x‖ := by
  have hu : 0 ≤ 1 + t := by linarith [exponent_nonneg A hA]
  obtain ⟨_,_,hf,_⟩ := (hc (1+t)).polygon
  obtain ⟨W,hW⟩ := hf 1
  have hsub : W ≤ kernel A := by
    have hk := hW.le (kernel A)
    rw [score, score, cost A hu, cost A hu, (rank_zero A).mpr le_rfl] at hk
    apply (rank_zero A).mp
    by_contra hn
    have hp : 0 < (rank A W : ℝ) := by positivity
    norm_num at hk
    nlinarith [dim_le A W]
  obtain ⟨δ,hδ,hle⟩ := hW.upper
  filter_upwards [eventually_ge_atTop 1, hle] with H hH hle x hx hxH
  rw [← applyQ_cast] at hx
  by_contra! hn
  refine hx (hsub (hle (Submodule.subset_span ⟨x, BoxData.mono_relax _ hH 1 hδ.le ?_, rfl⟩)))
  simpa [points A (zero_le_one.trans hH)] using And.intro hxH hn.le

theorem critical_span (hw : kernel A < W) (he : ratio A W = exponent A)
    {t c : ℝ} (ht : t < exponent A) (hpos : 0 < c) :
    ∀ᶠ H : ℝ in atTop, W ≤ Submodule.span ℚ
      (BoxData.cast '' {x | ‖x‖ ≤ c * H ∧ ‖value A x‖ ≤ H ^ (-t)}) := by
  have hp : 0 < 1 + exponent A := by linarith [exponent_nonneg A hA]
  obtain ⟨s,hs,hs'⟩ := exists_between (show max 0 ((1+t)/(1+exponent A)) < 1 by
    rw [max_lt_iff, div_lt_one hp]; exact ⟨one_pos, by linarith⟩)
  rw [max_lt_iff, div_lt_iff₀ hp] at hs
  obtain ⟨r,hr,hr'⟩ := exists_between hs'
  let u := s * (1 + exponent A)
  have hu : 0 ≤ u := (mul_pos hs.1 hp).le
  have hu' : r - u ≤ -t := by unfold u; linarith
  have hm (U) : score (data A u).cost s U ≤ score (data A u).cost s W := by
    rw [score, score, cost A hu, cost A hu]
    rw [ratio_eq A hw] at he
    unfold u
    have hs0 := hs.1
    linear_combination s * dim_le A U - s * he
  obtain ⟨δ,hδ,h⟩ := (hc u).span_of_max hm hr
  filter_upwards [h, eventually_ge_atTop 1, Arith.eventually_lt_mul_rpow hr' hpos]
    with H h hH hh
  rw [Real.rpow_one] at hh
  refine h.trans (Submodule.span_mono (Set.image_mono fun x hx ↦ ?_))
  have hx' := BoxData.mono_relax _ hH r (neg_nonpos.mpr hδ.le) hx
  rw [points A (zero_le_one.trans hH)] at hx'
  exact ⟨hx'.1.trans hh.le,hx'.2.trans (Real.rpow_le_rpow_of_exponent_le hH hu')⟩

theorem conclusion : Conclusion A where
  greatest := greatest A hA
  nonneg := exponent_nonneg A hA
  discrete := discrete A
  minResult := by
    refine minResult (fun H ↦ (isCompact_closedBall 0 H).finite_of_discrete.subset
      (fun _ hx ↦ mem_closedBall_zero_iff.mpr hx.2)) (Arith.MinLower.asymptotic
        (fun _ ht ↦ no_small A hA hc ht) ?_)
    intro t ht
    obtain ⟨W,hw,he⟩ := (greatest A hA).1
    filter_upwards [critical_span A hA hc hw he.symm ht one_pos] with H h
    by_contra hn
    refine hw.not_ge (h.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨x, ⟨hx,hv⟩, rfl⟩
    rw [one_mul] at hx
    change applyQ A _ = 0
    rw [applyQ_cast]
    exact not_ne_iff.mp fun hne ↦ hn ⟨x,hne,hx,hv⟩

end Rank

theorem RankCore.assemblyStep (hb : IntegralBoxTheorem) : RankCore := by
  intro E hE m n _ _ A hA ha
  exact Rank.conclusion A hA (Rank.conclusions A hb hE ha)

/-! ## Linear forms -/

namespace Single

variable {n : Type} [Fintype n] (y : n → ℝ)

omit [Fintype n] in
lemma row_ne (h : y ≠ 0) : row y ≠ 0 := fun e ↦ h (congrArg (fun A ↦ A ()) e)

lemma rank_one (W) (hw : Rank.kernel (row y) < W) : Rank.rank (row y) W = 1 :=
  le_antisymm ((Rank.rank_le ..).trans (by simp)) (Rank.rank_pos _ hw)

lemma value (x : n → ℤ) (i) : Rank.value (row y) x i = combination y x :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm ..

lemma dim : rationalRank y + finrank ℚ (Rank.kernel (row y)) = finrank ℚ (n → ℚ) := by
  classical
  let f := (LinearMap.proj ()).comp (Rank.applyQ (row y))
  have hf (x) : f x = ∑ i, y i * (x i : ℝ) := rfl
  have hk : Rank.kernel (row y) = f.ker :=
    le_antisymm (fun _ hx ↦ congrFun hx ()) (fun _ hx ↦ funext (fun _ ↦ hx))
  have hr : Submodule.span ℚ (Set.range y) = f.range := by
    rw [LinearMap.range_eq_map, ← (Pi.basisFun ℚ n).span_eq,
      Submodule.map_span, ← Set.range_comp]
    congr
    ext i
    simp [hf, Pi.single_apply, apply_ite]
  rw [rationalRank, hr, hk]
  exact f.finrank_range_add_finrank_ker

lemma exponent (h : y ≠ 0) : Rank.exponent (row y) = rationalRank y - 1 := by
  have htop := Rank.kernel_lt_top _ (row_ne y h)
  have hd := dim y
  rify at hd
  have he : Rank.ratio (row y) ⊤ = rationalRank y - 1 := by
    rw [Rank.ratio_eq _ htop, rank_one _ _ htop, finrank_top, Nat.cast_one]
    linarith
  refine le_antisymm (Rank.exponent_le _ (row_ne y h) ?_)
    (he.ge.trans (Rank.ratio_le_exponent _ htop))
  intro W hw
  rw [rank_one _ _ hw, Nat.cast_one]
  have hl := W.finrank_le
  rify at hl
  linarith

lemma result {E} (h : RankLaw E) (hy : y ≠ 0) (hm : ∀ i, y i ∈ E) :
    ListResult y (rationalRank y - 1) := by
  rw [← exponent y hy]
  have he (x : n → ℤ) : Rank.value (row y) x = fun _ ↦ combination y x :=
    funext (value y x)
  simpa [ListResult, he, funext_iff] using
    (h _ (row_ne y hy) fun _ ↦ hm).minResult

end Single

/-! ## Rational rank as dimension of a carrier -/

section

variable {K n : Type} [Field K] [CharZero K] [Finite n]
local notation "σ" => algebraMap ℚ K

lemma rationalRank_le_carrier {y : n → K} {W : Submodule ℚ (n → ℚ)}
    (h : y ∈ vecSpan σ W) : rationalRank y ≤ finrank ℚ W := by
  let b := finBasis ℚ W
  have he : vecSpan σ W = Submodule.span K (Set.range fun i ↦ vecMap σ (b i)) := by
    have hw := congrArg (Submodule.map W.subtype) b.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at hw
    conv_lhs => rw [← hw, vecSpan_span_range]
    rfl
  rw [he] at h
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ..).mp h
  refine le_trans ?_ ((rationalRank_le c).trans (by simp))
  have := FiniteDimensional.span_of_finite ℚ (Set.finite_range c)
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  change y i ∈ Submodule.span ℚ (Set.range c)
  rw [← hc, Finset.sum_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, vecMap_apply, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

lemma exists_carrier (y : n → K) :
    ∃ W : Submodule ℚ (n → ℚ), y ∈ vecSpan σ W ∧ finrank ℚ W = rationalRank y := by
  let U := Submodule.span ℚ (Set.range y)
  let lift (j) : U := ⟨y j, Submodule.subset_span ⟨j,rfl⟩⟩
  have := FiniteDimensional.span_of_finite ℚ (Set.finite_range y)
  let b := finBasis ℚ U
  let v (i) (j) := b.repr (lift j) i
  let W := Submodule.span ℚ (Set.range v)
  have h : y ∈ vecSpan σ W := by
    rw [vecSpan_span_range]
    refine (Submodule.mem_span_range_iff_exists_fun ..).mpr ⟨fun i ↦ b i, ?_⟩
    ext j
    rw [Finset.sum_apply]
    convert! congrArg U.subtype (b.sum_repr (lift j)) using 1
    all_goals try with_reducible_and_instances rfl
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, vecMap_apply, ← Algebra.smul_def, map_smul]
    rfl
  refine ⟨W, h, le_antisymm ?_ (rationalRank_le_carrier h)⟩
  exact (finrank_range_le_card _).trans (by rw [Fintype.card_fin]; exact le_rfl)

end

/-! ## Simultaneous approximation -/

namespace Sim

variable {n : Type} (θ : n → ℝ)

lemma v_ne : v θ ≠ 0 := fun h ↦ one_ne_zero (α := ℝ) (congrFun h none)

lemma mem {E : IntermediateField ℚ ℝ} (hm : ∀ i, θ i ∈ E) : ∀ i j, A θ i j ∈ E := by
  intro i j
  cases j
  · exact hm i
  · simp [A]
    split <;> simp

variable [Fintype n]

lemma eval (x : Option n → ℝ) (i) :
    (A θ).mulVec x i = x none * θ i - x (some i) := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_option, A, mul_comm, sub_eq_add_neg]

lemma ker : (A θ).mulVecLin.ker = Submodule.span ℝ {v θ} := by
  apply le_antisymm
  · intro x hx
    refine Submodule.mem_span_singleton.mpr ⟨x none, ?_⟩
    ext (_|i)
    · exact mul_one _
    · exact sub_eq_zero.mp ((eval θ x i).symm.trans (congrFun hx i))
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    change (A θ).mulVec (v θ) = 0
    ext
    simp [eval,v]

variable {W : Submodule ℚ (Option n → ℚ)}

lemma rank_mem (h : v θ ∈ vecSpan (algebraMap ℚ ℝ) W) :
    Rank.rank (A θ) W + 1 = finrank ℚ W := by
  have hl : Submodule.span ℝ {v θ} ≤ vecSpan (algebraMap ℚ ℝ) W :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)
  rw [← Rank.add_nullity (A θ), ker, inf_eq_right.mpr hl, finrank_span_singleton (v_ne θ)]

variable {s : ℕ} (hs : 0 < s) (hr : rationalRank (v θ) = s+1)
include hs hr

omit hs in
lemma cases_rank (W) :
    Rank.rank (A θ) W = finrank ℚ W ∨
      Rank.rank (A θ) W + 1 = finrank ℚ W ∧ s ≤ Rank.rank (A θ) W := by
  by_cases h : v θ ∈ vecSpan (algebraMap ℚ ℝ) W
  · have hl := rationalRank_le_carrier h
    have he := rank_mem θ h
    exact Or.inr ⟨he,by omega⟩
  · left
    have he := Rank.add_nullity (A θ) W
    rwa [ker, (Submodule.disjoint_span_singleton.mpr (fun hm ↦ (h hm).elim)).eq_bot,
      finrank_bot, add_zero] at he

lemma kernel : Rank.kernel (A θ) = ⊥ := by
  have h := cases_rank θ hr (Rank.kernel (A θ))
  rw [(Rank.rank_zero _).mpr le_rfl] at h
  exact Submodule.finrank_eq_zero.mp (by omega)

lemma ne : A θ ≠ 0 := by
  intro hz
  have h := kernel θ hs hr
  have : (1 : Option n → ℚ) ∈ Rank.kernel (A θ) := by
    rw [Rank.mem_kernel, Rank.applyQ_eq, hz]; simp
  rw [h, Submodule.mem_bot] at this
  exact one_ne_zero this

lemma exponent : Rank.exponent (A θ) = 1 / s := by
  have hp : 0 < (s : ℝ) := by positivity
  apply le_antisymm
  · refine Rank.exponent_le _ (ne θ hs hr) ?_
    intro W _
    rw [kernel θ hs hr, finrank_bot, Nat.cast_zero, sub_zero, add_mul, one_mul, one_div,
      ← div_eq_inv_mul]
    rcases cases_rank θ hr W with he | ⟨he,hl⟩
    · rw [he]
      exact le_add_of_nonneg_right (by positivity)
    · rw [← he, Nat.cast_add, Nat.cast_one]
      gcongr
      exact (one_le_div hp).mpr (by exact_mod_cast hl)
  · obtain ⟨W,hm,hw⟩ := exists_carrier (v θ)
    rw [hr] at hw
    have hlt : Rank.kernel (A θ) < W := by
      rw [kernel θ hs hr]
      exact bot_lt_iff_ne_bot.mpr fun hz ↦ by rw [hz, finrank_bot] at hw; simp at hw
    have he := Nat.succ.inj ((rank_mem θ hm).trans hw)
    refine le_trans ?_ (Rank.ratio_le_exponent _ hlt)
    rw [Rank.ratio, he, hw, kernel θ hs hr, finrank_bot]
    push_cast
    rw [sub_zero, add_div, div_self hp.ne', add_sub_cancel_left]

omit hs hr

lemma sim_le (q : ℤ) (p : n → ℤ) :
    simError θ q ≤ ‖fun i ↦ (q : ℝ) * θ i - p i‖ := by
  change _ ≤ ‖(q : ℝ) • θ - fun i ↦ (p i : ℝ)‖
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem ⟨p,rfl⟩

lemma round_eq (q : ℤ) :
    ‖fun i ↦ (q : ℝ) * θ i - round ((q : ℝ) * θ i)‖ = simError θ q := by
  refine le_antisymm ((Metric.le_infDist (Set.range_nonempty _)).mpr ?_) (sim_le θ q _)
  rintro _ ⟨p,rfl⟩
  rw [dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
    le_trans (round_le _ (p i)) (norm_le_pi_norm (fun i ↦ (q : ℝ) * θ i - p i) i)

lemma least (q : ℤ) :
    IsLeast (Set.range fun p : n → ℤ ↦ ‖fun i ↦ (q : ℝ) * θ i - p i‖) (simError θ q) :=
  ⟨⟨_, round_eq θ q⟩, Set.forall_mem_range.mpr (sim_le θ q)⟩

lemma value (x : Option n → ℤ) :
    Rank.value (A θ) x = fun i ↦ (x none : ℝ) * θ i - x (some i) :=
  funext (eval θ _)

lemma down_nonneg (x : Option n → ℤ) (hx : Rank.value (A θ) x ≠ 0) (hq : 0 ≤ x none) :
    ∃ q : ℤ, 1 ≤ q ∧ (q : ℝ) ≤ ‖x‖ ∧ simError θ q ≤ ‖Rank.value (A θ) x‖ := by
  by_cases hz : x none = 0
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have he : Rank.value (A θ) x i = -(x (some i) : ℝ) := by simp [value,hz]
    have hi : x (some i) ≠ 0 := by simpa [he] using hi
    have hp : 1 ≤ ‖x (some i)‖ := by
      rw [Int.norm_eq_abs]
      exact_mod_cast (Int.one_le_abs hi)
    refine ⟨1,le_rfl,by simpa using hp.trans (norm_le_pi_norm ..),?_⟩
    refine le_trans ?_ (norm_le_pi_norm _ i)
    rw [he, norm_neg, ← round_eq]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ ↦ ?_
    exact (abs_sub_round _).trans ((by norm_num : (1:ℝ) / 2 ≤ 1).trans hp)
  · rw [value]
    exact ⟨_,by omega,(le_abs_self _).trans (norm_le_pi_norm x none), sim_le θ _ _⟩

lemma down (x : Option n → ℤ) (hx : Rank.value (A θ) x ≠ 0) :
    ∃ q : ℤ, 1 ≤ q ∧ (q : ℝ) ≤ ‖x‖ ∧ simError θ q ≤ ‖Rank.value (A θ) x‖ := by
  by_cases h : 0 ≤ x none
  · exact down_nonneg θ x hx h
  have he : Rank.value (A θ) (-x) = -Rank.value (A θ) x := by ext; simp [value] <;> ring
  simpa [he] using down_nonneg θ (-x) (by simpa [he]) (neg_nonneg.mpr (le_of_not_ge h))

include hs hr

lemma up (q : ℤ) (hq : 1 ≤ q) :
    ∃ x, Rank.value (A θ) x ≠ 0 ∧ ‖x‖ ≤ (1 + ‖θ‖) * q ∧
      ‖Rank.value (A θ) x‖ ≤ 1 * simError θ q := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let x (i : Option n) : ℤ := i.elim q fun j ↦ round ((q : ℝ) * θ j)
  refine ⟨x, ?_, ?_, by rw [value, one_mul]; exact (round_eq θ q).le⟩
  · rw [← Rank.applyQ_cast]
    intro hz
    have h : BoxData.cast x ∈ Rank.kernel (A θ) := hz
    rw [kernel θ hs hr, Submodule.mem_bot] at h
    have : q = 0 := by exact_mod_cast (show (q : ℚ) = 0 from congrFun h none)
    omega
  · have hp : (0:ℝ) ≤ q := by linarith
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    rintro (_|i) <;> rw [Int.norm_eq_abs]
    · change |(q:ℝ)| ≤ _
      rw [abs_of_nonneg hp]
      nlinarith [norm_nonneg θ]
    · have aux (a b : ℝ) : |a| ≤ |b| + |b-a| := by grind
      refine (aux _ ((q : ℝ) * θ i)).trans ?_
      rw [abs_mul, abs_of_nonneg hp]
      have hl : _ := abs_sub_round ((q : ℝ) * θ i)
      have hi : |θ i| ≤ ‖θ‖ := norm_le_pi_norm θ i
      dsimp [x]
      nlinarith

lemma result {E} (h : RankLaw E) (hm : ∀ i, θ i ∈ E) : Simultaneous θ (1 / s) := by
  suffices m : MinResult (fun q : ℤ ↦ 1 ≤ q) (fun q ↦ q) (simError θ) (1 / s) from
    ⟨least θ, fun hq ↦ m.asymptotic.lower.error_pos hq,m,m.ordinary (by positivity)⟩
  have ha := (h _ (ne θ hs hr) (mem θ hm)).minResult.asymptotic
  rw [exponent θ hs hr] at ha
  refine minResult (fun H ↦ (Set.finite_Icc 1 ⌊H⌋).subset fun _ hq ↦
    ⟨hq.1,Int.le_floor.mpr hq.2⟩) ?_
  exact (ha.lower.transfer_scaled (by positivity) one_pos (up θ hs hr)).asymptotic
    (ha.upper.transfer (down θ))

end Sim

theorem ListsCore.assemblyStep : ListsCore := by
  intro E h
  refine ⟨fun y ↦ Single.result y h, ?_,
    fun θ hm _ hs hr ↦ Sim.result θ hs hr h hm⟩
  intro ι _ _ y hy hm
  rw [← rationalRank_independent hy]
  exact Single.result y h (fun he ↦ hy.ne_zero (Classical.ofNonempty) (congrFun he _)) hm

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Armory_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arms (paper 6)

Interface between the curve-theoretic source of comparisons, the loop gate, and
the arithmetic exchange proof. An `Arm` is a comparison equipped with a family
of elementary "loop actions", and additional modular data for transporting
sheet labels across embeddings.

Ultimately we need comparisons assembled by tensor products and sums. They
have loop actions coming from *a single factor each*, embedded in a bigger
matrix space; simultaneously we embed the modular position groups. To permit
a loop-gate proof independent of the precise details of the assembly, we give
the notion `Repeat` and ask for the gate for a primitive loop uniformly for
every `Repeat`.

Every construction, including the modular data, is made over a single base
number field `K`, enlarged at the outset to contain the fields for all the
relevant curves.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open NumberField Arith
open scoped Matrix

/-! ## Repetition of an action -/

section
variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

namespace Repeat

variable {a : n → ℕ} {b : m → ℕ} (r : Repeat a b) {R S : Type} [CommRing R] [CommRing S]

lemma lift_map (M : Matrix n n R) {F : Type*} [FunLike F R S] [ZeroHomClass F R S]
    [OneHomClass F R S] (f : F) :
    r.lift (M.map f) = (r.lift M).map f := by
  ext i j
  rw [Matrix.map_apply]
  obtain h|⟨k,l,h⟩ := r.entry i j
  · rw [h, h, Matrix.one_apply, Matrix.one_apply]
    split <;> simp
  · rw [h, h, Matrix.map_apply]

lemma liftGL_injective : Function.Injective (r.liftGL (R := R)) := by
  intro x y h
  replace h := congrArg (fun z : GL m R => (z : Matrix m m R)) h
  exact Units.ext (r.lift_injective h)

end Repeat
end

/-! ## Arms -/

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_RootI
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Archimedean embeddings over ℚ(i)

For a number field K containing a specified square root `i` of -1,
work with embeddings sending it to the standard square root of -1.
Every absolute value above infinity is accounted for.

This file provides notation for the embeddings of K obtained when
composing with embeddings of qbar, to index the archimedean places of
(possibly varying) extensions while leaving them implicit.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.RootI
open NumberField

lemma QI_sq : QI ^ 2 = -1 := Subtype.ext Complex.I_sq

lemma good_conj {σ : qbar →+* ℂ} (h : ¬ Good σ) :
    Good ((starRingEnd ℂ).comp σ) := by
  have he : σ QI ^ 2 = Complex.I ^ 2 := by rw [← map_pow, QI_sq, map_neg, map_one, Complex.I_sq]
  have he' := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left h
  unfold Good
  simp [he']

end OAI.NumberTheory.Transcendence.Arith.RootI
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Armory_ArcPrimitives
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.compound_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.mat_compound _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.mat_reindex _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Cmd.run_nil _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Stage.orient_inclusion _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Stage.place_inclusion _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arc primitives (paper 6)

Primitive comparisons with the arc property for their loops.
`ArcPrimitivesGenerate` is the target for the geometric source
of these comparisons.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open NumberField Arith Arc Matrix

variable {K : Type} [Field K] [NumberField K]
variable {d : Type} [Fintype d] [DecidableEq d]
variable (i : RootI K) (A : Arm K d) (v : InfinitePlace K)

namespace Arm

variable (σ : GQ)

lemma endpoint_period :
    ((A.endpoint i v).period σ).val = A.cmp.mat (i.move v (emb σ)) := rfl

lemma endpoint_orient (n : ℕ) [NeZero n] :
    ((A.endpoint i v).orient σ n).val = A.orient v (emb σ) n := rfl

lemma transition_dR (g g' : GL d ℤ) :
    ((A.transition i v g).dR σ g').val =
      A.cmp.mat (i.move v (emb σ)) * g'.val.map (Int.castRingHom ℂ) *
        (A.cmp.mat (i.move v (emb σ)))⁻¹ := by
  rw [← endpoint_period]
  simp [Transition.dR, transition]

lemma transition_step (g g' : GL d ℤ) (n : ℕ) [NeZero n] :
    ((A.transition i v g).step σ n g').val =
      (A.orient v (emb σ) n)⁻¹ * g'.val.map (Int.castRingHom _) *
        A.orient v (emb σ) n := by
  rw [← endpoint_orient (i := i)]
  simp [Transition.step, transition]

end Arm

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Armory_Key
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Key interface for arms
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith

theorem Arm.Lifted.mono {P Q : ArmClass} (h : P.Le Q)
    {K : Type} [Field K] [NumberField K] {i : RootI K}
    {n : Type} [Fintype n] [DecidableEq n] {A : Arm K n} (hA : A.Lifted P i) :
    A.Lifted Q i := by
  intro v g hg
  obtain ⟨d,fd,dd,B,hB,r,hr⟩ := hA hg
  exact ⟨d,fd,dd,B,h hB,r,hr⟩

theorem KeyFromArm.mono {P Q : ArmClass} (h : P.Le Q) (hQ : KeyFromArm Q) :
    KeyFromArm P :=
  fun K _ _ i n _ _ A hA => hQ K i n A (hA.mono h)

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Armory_Assembly
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Assembling comparisons (paper 6)

Given a class of primitive armed comparisons, we form a `CmpFamily` containing
all primitive comparisons, and still small enough to inherit Key via
`KeyFromArm`. Namely we take projections of arbitrary armed comparisons in
which every elementary loop action comes from a primitive factor.

The point is that this relaxed class is already closed under direct sums and
tensor products. The two constructions are similar: loops inherited from each of
two factors independently; their block actions on combined matrices obey
conjugation compatibilities by functoriality. Orbit-span arguments for these
loops reduce to separating the two factors. We package each construction
as a `Join`, to expose and prove the common features once for both.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Matrix NumberField
open scoped Kronecker

variable {K : Type} [Field K]
variable {n m d : Type} [Fintype n] [Fintype m] [Fintype d]
  [DecidableEq n] [DecidableEq m] [DecidableEq d]
variable {a : n → ℕ} {b : m → ℕ} {e : d → ℕ}

/-! ## Common construction -/

namespace ArmClass

open Arith

variable [NumberField K] (P : ArmClass) (i : RootI K)
variable {n m : Type} [Fintype n] [Fintype m]

variable {P i} {x : Comparison K n} {y : Comparison K m}

lemma family_mem [DecidableEq n] {A : Arm K n} (h : P.mem i A) : (P.family i).mem A.cmp :=
  Assembled.of_lifted (fun _ g hg => ⟨n, _, _, A, h, .refl A, g, hg, rfl⟩)

theorem family_key (h : KeyFromArm P) [DecidableEq n] (hx : (P.family i).mem x) :
    Key i x := by
  obtain ⟨d,fd,dd,A,hA,⟨p⟩⟩ := hx
  exact h K i d A hA n x p

end ArmClass
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_PolyAction_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PolyAction.Mon.homogEquiv_apply _root_.OAI.NumberTheory.Transcendence.PolyAction.affMat_one _root_.OAI.NumberTheory.Transcendence.PolyAction.coeffVec_fromCoeffs _root_.OAI.NumberTheory.Transcendence.PolyAction.evalVec_apply_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution matrices

For fixed input and output lists of monomials, a polynomial substitution defines
a matrix. Rows correspond to output monomials, columns to input monomials; entries
are coefficients. Thus matrices act covariantly on evaluation columns (when closed
on the chosen lists). Affine specialization `affMat` indexes all monomials with a
total degree cutoff. We use ordinary monomials, not divided by factorials; for
instance the evaluation column always has coefficient 1 in degree zero.

This file has definitions and basics of the index `Mon`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ : Type*} {d : ℕ}

namespace Mon

theorem apply_le (m : Mon σ d) (i : σ) : m.val i ≤ d :=
  (Finsupp.le_degree i m.val).trans m.le

theorem card_le (σ : Type*) [Fintype σ] (d : ℕ) :
    Fintype.card (Mon σ d) ≤ (d + 1) ^ Fintype.card σ := by
  classical
  let f (m : Mon σ d) (i : σ) : Fin (d+1) := ⟨m.val i, Nat.lt_succ_iff.mpr (m.apply_le i)⟩
  have hf : Function.Injective f := by
    intro x y h; ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective f hf

end Mon

open MvPolynomial

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Clock
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Clock.aff_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.L_central _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.L_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.drift_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.drift_yStep _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint clock spaces and operator filtration

Paper 6 §i15 (algebra) and §i16 (space for one active slot), with
**dual scalar clocks**. Scalar registers are now ordinary polynomials:
offsets translate the variables instead of multiplying by exponentials.
This turns all the gauges needed during exchange into affine substitutions,
which preserve a joint downward-closed finite mask (`Clock`).

We also replace explicit Weyl/shadow calculus with a finite matrix
filtration (`Filtered`). It has two types of conditions:

* limited degree rise, for joint and scalar degrees;
* limited degree drop **at every translated origin**, for flags consisting
  of a scalar variable and the slow variables in the same sample slice.

The former lets us budget space without boundary/truncation errors.
The latter will make it easy to conjugate filtered operators by gauges,
compose them, and re-express them via limited-order divided derivatives.

Here are standalone definitions and basic lemmas; in particular these
definitions are independent of estimates/parameters for their use in the
loop construction and arithmetic bridge.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

namespace Clock

variable {I C Y : Type}

/-! ## Degree functions -/

/-! ## Indices -/

variable (k : Clock I C Y)

variable {k}

namespace Idx

variable [Fintype I] [Fintype C] [Fintype Y]

theorem card_le (k : Clock I C Y) :
    Fintype.card k.Idx ≤ (k.order + 1) ^ Fintype.card (Alphabet I C Y) :=
  (Fintype.card_le_of_embedding (toMon k)).trans (PolyAction.Mon.card_le ..)

end Idx

/-! ## Affine substitutions -/

variable {R S : Type*}

section
variable [CommSemiring R]

open scoped Matrix

theorem yMat_eq [iI : DecidableEq I] [iC : DecidableEq C] (M : I → Matrix Y Y R) :
    yMat C M = Matrix.blockDiagonal (fun i ↦ Matrix.fromBlocks 1 0 0 (M i)) := by
  unfold yMat
  congr!

theorem yMat_upper (M : I → Matrix Y Y R) :
    Upper (yMat C M) := by
  classical
  rw [yMat_eq]
  exact Upper.of_blocks _ _

theorem yMat_one [DecidableEq I] [DecidableEq C] [DecidableEq Y] :
    yMat C (fun _ : I ↦ (1 : Matrix Y Y R)) = 1 := by
  simp only [yMat_eq, Matrix.fromBlocks_one]
  exact Matrix.blockDiagonal_one

theorem yMat_map [CommSemiring S] (M : I → Matrix Y Y R) (f : R →+* S) :
    (yMat C M).map f = yMat C (fun i ↦ (M i).map f) := by
  classical
  simp only [yMat_eq, Matrix.blockDiagonal_map _ f (map_zero f), Matrix.fromBlocks_map,
    Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_zero _ (map_zero f)]

variable [Fintype I] [Fintype C] [Fintype Y]

theorem yMat_mul (M N : I → Matrix Y Y R) :
    yMat C (fun i ↦ M i * N i) = yMat C M * yMat C N := by
  classical
  simp [yMat_eq, ← Matrix.blockDiagonal_mul, Matrix.fromBlocks_multiply]

end

end Clock

/-! ## Matrix support relations -/

section
variable {m n k R S : Type*}

namespace Routed

variable {p : m → n → Prop} {M N : Matrix m n R}

section
variable [Zero R]

theorem zero : Routed p (0 : Matrix m n R) :=
  fun _ _ h ↦ (h rfl).elim

theorem mono (h : Routed p M) {q : m → n → Prop} (hle : ∀ ⦃x y⦄, p x y → q x y) :
    Routed q M :=
  fun _ _ hn ↦ hle (h hn)

theorem map [Zero S] (h : Routed p M) (f : R → S) (hf : f 0 = 0) :
    Routed p (M.map f) := by
  intro x y hne
  by_contra hxy
  exact hne (by rw [Matrix.map_apply, h.eq_zero hxy, hf])

end

end Routed
end

/-! ## Operator filtration -/

namespace Clock

variable {I C Y : Type} {k k' k'' : Clock I C Y} {R : Type*}

variable {q r : I → ℕ}

theorem DropRel.mono {d : k'.Idx} {e : k.Idx}
    (h : DropRel q d e) (hle : q ≤ r) : DropRel r d e :=
  fun i c ↦ (h i c).trans (Nat.add_le_add_left (hle i) _)

variable [Fintype I] [Fintype C] [Fintype Y] [CommRing R]

namespace Filtered

variable {M N : Matrix k'.Idx k.Idx R}

theorem mono (h : Filtered q M) (hle : q ≤ r) : Filtered r M :=
  ⟨h.rise, fun u ↦ (h.drop u).mono fun _ _ hd ↦ hd.mono hle⟩

theorem zero : Filtered q (0 : Matrix k'.Idx k.Idx R) :=
  ⟨.zero, fun _ ↦ by rw [Matrix.mul_zero, Matrix.zero_mul]; exact .zero⟩

end Filtered

end Clock
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Core_Pace
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pace of asymptotics in the Sharp proof

Parameters from §i7 'Scales and order of limits' of Paper 6. The asymptotics
are for `L` tending to infinity, then along the `fast L` filter of compatible
data, called Paces. This just takes sample scales increasing sufficiently
fast (but not according to any particular formula), and requires divisibility
to avoid rounding lengths.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Pace

namespace Pace
open Filter

theorem tendsto_T (L : ℕ) : Tendsto T (fast L) atTop :=
  tendsto_comap

variable {L : ℕ} (p : Pace L)

theorem w_pos (i : Samples L) : 0 < p.w i :=
  (pow_pos p.T_pos _).trans_le (p.w_lb i)

theorem m_pos (L : ℕ) : 0 < m L :=
  pow_pos (by decide : 0 < (2 : ℕ)) _

instance instNeZeroNatM : NeZero (m L) := ⟨(m_pos L).ne'⟩

theorem N_lb : p.T^20 ≤ p.N := by
  rw [show 20 = 10+10 from rfl, pow_add]
  exact (Nat.mul_le_mul (p.w_lb 0) (p.D_lb 0)).trans_eq (p.N_eq 0)

theorem N_pos : 0 < p.N :=
  (pow_pos p.T_pos _).trans_le p.N_lb

end Pace

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Exchange
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.finiteIndex_GK _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exchange interface

Counterpart of paper 6 §i16. The central specification here is
`AdmitsSwap`, for one high and a family of low charts (constant
matrices, repeated across the samples). All its high and low models
are given **in base coordinates** as are all norms and errors.

Exchange acts on

* the active clock mask,
* a **slot**: (payload, buffer) × (coarse, carrier).

The position at which to take a gauge consists only of payload and
coarse coordinates. Exchange is to swap payload with carrier at high,
in the gauge frame and up to small faults. A displacement of payload
afterwards can give a desired scalar translation at high, while at low
the same displacement gives *some* affordable scalar translation.

We thus allow nonzero moves even at low. In return the low model for
the exchange itself can be cleaner: in the gauge frame just a filtered
operator (blockwise on the clocks), plus thin rank loss.
-/

section
noncomputable section

set_option maxSynthPendingDepth 4

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace Bridge

open Pace Seed

open scoped Kronecker

/-! ## Matrix tools -/

section
variable {m n v k l h R S : Type*}

variable [Semiring R] [Fintype n]

theorem cut_mul [Fintype l] (A : Matrix (m × k) (n × l) R) (B : Matrix (n × l) (v × h) R) (i j) :
    cut (A * B) i j = ∑ t, cut A i t * cut B t j := by
  apply Matrix.ext
  intro x y
  simp only [cut_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right]

end

section
variable {m n k l R S : Type} {r s : ℝ}

namespace Factors
section
variable [Semiring R] {A B : Matrix m n R}

theorem mono (h : Factors r A) (hle : r ≤ s) : Factors s A :=
  let ⟨d, f, hd, hA⟩ := h; ⟨d, f, hd.trans hle, hA⟩

theorem rows [Fintype m] (A : Matrix m n R) : Factors (Fintype.card m) A := by
  classical exact ⟨m, inferInstance, le_rfl, 1, A, Matrix.one_mul _⟩

theorem submatrix (h : Factors r A) (i : k → m) (j : l → n) :
    Factors r (A.submatrix i j) := by
  obtain ⟨d, f, hd, U, V, rfl⟩ := h
  exact ⟨d, f, hd, _, _, Matrix.submatrix_mul_equiv U V i (Equiv.refl d) j⟩

end

theorem kronecker [CommSemiring R] {A : Matrix m n R} {B : Matrix k l R}
    (h : Factors r A) (h' : Factors s B) :
    Factors (r * s) (A ⊗ₖ B) := by
  obtain ⟨d, f, hd, U, V, rfl⟩ := h
  obtain ⟨d', f', hd', U', V', rfl⟩ := h'
  refine ⟨d × d', inferInstance, ?_, _, _, (Matrix.mul_kronecker_mul ..).symm⟩
  rw [Fintype.card_prod, Nat.cast_mul]
  exact mul_le_mul hd hd' (by positivity) ((Nat.cast_nonneg _).trans hd)

end Factors
end

/-! ## Arithmetic gate height -/

section
open MvPolynomial

variable {m n V : Type*} {b b' : ℝ} {d d' : qbar}

namespace Den

theorem mono (h : Den b d) (hle : b ≤ b') : Den b' d :=
  ⟨h.ne, h.integral, fun σ ↦ (h.house σ).trans (Real.exp_le_exp.mpr hle)⟩

theorem one : Den 0 1 :=
  ⟨one_ne_zero, isIntegral_one, fun σ ↦ by simp⟩

theorem mul (h : Den b d) (h' : Den b' d') : Den (b + b') (d * d') where
  ne := mul_ne_zero h.ne h'.ne
  integral := h.integral.mul h'.integral
  house σ := by
    rw [map_mul, norm_mul, Real.exp_add]
    exact mul_le_mul (h.house σ) (h'.house σ) (norm_nonneg _) (Real.exp_pos _).le

theorem pow (h : Den b d) (e : ℕ) : Den (e * b) (d ^ e) := by
  induction e with
  | zero => simpa using Den.one
  | succ e ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul h

end Den

end

/-! ## Parameters -/

/-! ## Positions and slot labels -/

namespace Tiles

end Tiles

/-! ## Exchange specification -/

open Filter

end Bridge
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_MvPolynomial_Hasse
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hasse derivatives of multivariate polynomials

General-purpose API for Taylor expansion in several variables over an
arbitrary commutative semiring. Includes the multi-index binomial coefficients
`Finsupp.choose`.

* `MvPolynomial.hasseSeries`: universal expansion `p ↦ p(X + Y)`.
* `MvPolynomial.hasse k`: the `Y^k` coefficient, as a linear map. Explicit
  formulas `hasse_monomial`, `coeff_hasse`, `hasse_mul`, `hasse_hasse`.
* `MvPolynomial.eval₂Hom_add_vars`: Taylor expansion at arbitrary values in
  a commutative semiring.
* `MvPolynomial.translate`: translation of variables by a constant vector;
  coefficients via Hasse derivatives.
-/

section
noncomputable section

variable {σ : Type*}

namespace Finsupp

variable (n k : σ →₀ ℕ)

theorem choose_of_support_subset {s : Finset σ} (h : k.support ⊆ s) :
    n.choose k = ∏ i ∈ s, (n i).choose (k i) :=
  k.prod_of_support_subset h _ fun _ _ => Nat.choose_zero_right _

variable {n k}

theorem choose_ne_zero_iff : n.choose k ≠ 0 ↔ k ≤ n := by
  simp only [choose, prod, Finset.prod_ne_zero_iff, mem_support_iff, Nat.choose_ne_zero_iff]
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases hi : k i = 0
  · simp [hi]
  exact h i hi

@[simp] theorem choose_eq_zero_iff : n.choose k = 0 ↔ ¬ k ≤ n :=
  not_ne_iff.symm.trans (not_congr choose_ne_zero_iff)

variable (n k)

theorem choose_add_single (i : σ) :
    (n + single i 1).choose k =
      n.choose k + (if k i = 0 then 0 else n.choose (k - single i 1)) := by
  classical
  let s := insert i k.support
  have hi : i ∈ s := Finset.mem_insert_self ..
  have hk : k.support ⊆ s := Finset.subset_insert ..
  rw [choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ (support_tsub.trans hk), ← s.mul_prod_erase _ hi]
  rw [show ∏ x ∈ s.erase i, ((n + single i 1 : σ →₀ ℕ) x).choose (k x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    show ∏ x ∈ s.erase i, (n x).choose ((k - single i 1 : σ →₀ ℕ) x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    add_apply, tsub_apply, single_eq_same]
  split_ifs with h
  · simp [h]
  rw [Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero h), add_mul, add_comm]

end Finsupp

namespace MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)

theorem hasse_C [DecidableEq σ] (a : R) :
    hasse k (C a) = if k = 0 then C a else 0 := by
  simp only [← coeff_hasseSeries, hasseSeries_C, coeff_C, eq_comm]

theorem hasse_X_mul (i : σ) :
    hasse k (X i * p) =
      X i * hasse k p + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  classical
  rw [← coeff_hasseSeries, map_mul, hasseSeries_X, add_mul, coeff_add_apply, coeff_C_mul_apply, coeff_X_mul_apply]
  simp only [coeff_hasseSeries, Finsupp.mem_support_iff, Ne, ite_not]

theorem hasse_mul_X (i : σ) :
    hasse k (p * X i) =
      hasse k p * X i + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  rw [mul_comm, hasse_X_mul, mul_comm]

theorem hasse_monomial (a : R) :
    hasse k (monomial n a) = monomial (n - k) (n.choose k * a) := by
  classical
  induction n using Finsupp.induction_add_single_one generalizing k with
  | zero =>
    rw [← C_apply, hasse_C]
    split_ifs with h
    · simp [h]
    · rw [Finsupp.choose_eq_zero_iff.mpr (by simpa), Nat.cast_zero, zero_mul, map_zero]
  | add_single n i ih =>
    rw [monomial_add_single, pow_one, hasse_mul_X, ih, ih, Finsupp.choose_add_single,
      Nat.cast_add, add_mul, map_add]
    congr 1
    · by_cases h : k ≤ n
      · rw [← tsub_add_eq_add_tsub h, monomial_add_single, pow_one]
      · simp [Finsupp.choose_eq_zero_iff.mpr h]
    · split_ifs with h
      · simp
      rw [tsub_tsub_eq_add_tsub_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]

section Translate

variable (a b : σ → R)

theorem translate_eq_map_eval : translate a p = map (eval a) (hasseSeries p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem coeff_translate : coeff k (translate a p) = eval a (hasse k p) := by
  rw [translate_eq_map_eval, coeff_map_apply, coeff_hasseSeries]

end Translate

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_PolyAction_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition of polynomial substitutions

Generic composition and evaluation laws, under a closure condition `ClosedOn` checking
support containment in a chosen monomial list. Their affine specializations on the
monomials of degree `≤ d` have no side conditions.

Also weight estimates for supports, including the following flag preservation. Given
weights per variable, if nonzero entries in the affine map entail input weight ≤
output weight (taking input weight zero for translations), then nonzero entries of
its monomial substitution matrix also entail input weight ≤ output weight (for
additive weights on monomials).

`AGL.sym` is the representation of the affine group on monomial values.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}

open MvPolynomial
open scoped Matrix

variable [CommSemiring R] [CommSemiring S]

section subMat

variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)

lemma map_subMat (φ : R →+* S) :
    (subMat out inp f).map φ = subMat out inp (fun i => map φ (f i)) := by
  ext i j
  rw [Matrix.map_apply, subMat_apply, ← coeff_map, map_monoEval, subMat_apply]

end subMat

section affine

variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)

lemma map_affine (φ : R →+* S) (i : τ) :
    map φ (affine M b i) = affine (M.map φ) (φ ∘ b) i := by
  simp [affine]

end affine

section affMat

variable [Fintype σ] (d : ℕ) (M : Matrix τ σ R) (b : τ → R)

lemma fromCoeffs_affMat (m : Mon τ d) :
    fromCoeffs (affMat d M b m) = monoEval m.val (affine M b) :=
  (closedOn_affine d M b).sum_monomial Mon.val_injective m

end affMat

end OAI.NumberTheory.Transcendence.PolyAction

/-!
## Affine group on monomials

The representation on monomial evaluations and its polynomial formula.
In positive characteristic, still uses ordinary monomials (do not identify
it with a symmetrized tensor power via division).
-/
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_PolyAction_Triangular
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Translation and triangularity

Binomial formula for translation matrices on monomials; top-degree
block depends only on the linear part.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial

variable {σ τ R : Type*} [Fintype σ] [CommSemiring R] {d : ℕ}

section shift
variable [DecidableEq σ]

lemma bind₁_affine_shift (b : σ → R) : bind₁ (affine 1 b) = translate b := by
  ext i
  simp [affine, Matrix.one_apply, add_comm]

lemma coeff_monoEval_affine_shift (b : σ → R) (m n : σ →₀ ℕ) :
    coeff n (monoEval m (affine 1 b)) = (m.choose n : R) * monoEval (m - n) b := by
  rw [← bind₁_monomial_one, bind₁_affine_shift, coeff_translate, hasse_monomial,
    mul_one, eval_monomial]
  rfl

end shift

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Affine
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine substitutions on joint clocks and operator filtration

Upper affine substitutions preserve all masks. Their conjugation
action—also for rectangular operators—preserves the filtration, since
for any chosen origin we may change the origin on the other side of the
substitution and just need the support of a linear substitution.

Thus we get gauges. We also give basic operation and base-change lemmas.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Clock

open PolyAction MvPolynomial
open scoped Matrix

variable {I C Y : Type} {R S : Type*}

section
variable [CommSemiring R]
variable {M N : Matrix (Alphabet I C Y) (Alphabet I C Y) R}

variable [Fintype I] [Fintype C] [Fintype Y] (k : Clock I C Y)

theorem aff_apply (M : Matrix (Alphabet I C Y) (Alphabet I C Y) R) (v) (d e) :
    k.aff M v d e = coeff d.val (monoEval e.val (affine M v)) := rfl

theorem aff_map [CommSemiring S] (M : Matrix (Alphabet I C Y) (Alphabet I C Y) R)
    (v) (f : R →+* S) :
    (k.aff M v).map f = k.aff (M.map f) (f ∘ v) := by
  rw [aff, Matrix.transpose_map, map_subMat, aff]
  simp_rw [map_affine]

theorem aff_zero_map [CommSemiring S] (M : Matrix (Alphabet I C Y) (Alphabet I C Y) R)
    (f : R →+* S) :
    (k.aff M 0).map f = k.aff (M.map f) 0 := by
  rw [aff_map, show f ∘ (0 : Alphabet I C Y → R) = 0 from funext fun _ ↦ map_zero f]

theorem shift_map [CommSemiring S] (u : Alphabet I C Y → R) (f : R →+* S) :
    (k.shift u).map f = k.shift (f ∘ u) := by
  classical
  rw [shift_eq, aff_map, Matrix.map_one _ (map_zero f) (map_one f), shift_eq]

theorem shift_apply (u : Alphabet I C Y → R) (d e : k.Idx) :
    k.shift u d e = (e.val.choose d.val : R) * monoEval (e.val - d.val) u := by
  classical
  rw [shift_eq, aff_apply]
  exact coeff_monoEval_affine_shift ..

theorem shift_eq_zero (u : Alphabet I C Y → R) {d e : k.Idx} (h : ¬d.val ≤ e.val) :
    k.shift u d e = 0 := by
  rw [shift_apply, Finsupp.choose_eq_zero_iff.mpr h, Nat.cast_zero, zero_mul]

theorem yLift_mul (M N : I → Matrix Y Y R) :
    k.yLift (fun i ↦ M i * N i) = k.yLift N * k.yLift M := by
  rw [yLift, yLift, yLift, aff_mul _ (yMat_upper M), Matrix.mulVec_zero, zero_add, yMat_mul]

theorem yLift_map [CommSemiring S] (M : I → Matrix Y Y R) (f : R →+* S) :
    (k.yLift M).map f = k.yLift (fun i ↦ (M i).map f) := by
  rw [yLift, aff_zero_map, yMat_map, yLift]

variable [DecidableEq I] [DecidableEq C] [DecidableEq Y]

theorem yLift_one : k.yLift (R := R) (fun _ ↦ 1) = 1 := by
  rw [yLift, yMat_one, aff_one]

end

/-! ## Recentering, products, base change -/

variable [Fintype I] [Fintype C] [Fintype Y] [CommRing R] [CommRing S]
variable {a b c : Clock I C Y} {q r : I → ℕ}

theorem center_map (u : Alphabet I C Y → R) (F : Matrix b.Idx a.Idx R) (f : R →+* S) :
    (center u F).map f = center (f ∘ u) (F.map f) := by
  have h : f ∘ (-u) = -(f ∘ u) := funext fun _ ↦ map_neg f _
  rw [center, Matrix.map_mul, Matrix.map_mul, shift_map, shift_map, h, center]

theorem eval₂_symbol (F : Matrix b.Idx a.Idx R) (f : R →+* S) (u : Alphabet I C Y → S) :
    (symbol F).map (eval₂Hom f u) = center u (F.map f) := by
  rw [symbol, center_map]
  rw [show (eval₂Hom f u) ∘ X = u from funext (eval₂Hom_X' f u)]
  exact congrArg (center u) (Matrix.ext fun i j ↦ eval₂Hom_C f u (F i j))

theorem eval_symbol (F : Matrix b.Idx a.Idx R) (u : Alphabet I C Y → R) :
    (symbol F).map (eval u) = center u F :=
  eval₂_symbol F (RingHom.id R) u

namespace Filtered

variable {F : Matrix b.Idx a.Idx R}

variable [Infinite R] [IsDomain R] in
theorem drop_symbol (h : Filtered q F) : Routed (DropRel q) (symbol F) := by
  intro x y hne
  by_contra hxy
  apply hne
  apply MvPolynomial.funext
  intro u
  rw [map_zero]
  change (symbol F).map (eval u) x y = 0
  rw [eval_symbol]
  exact (h.drop_center u).eq_zero hxy

theorem map [Infinite R] [IsDomain R] (h : Filtered q F) (f : R →+* S) :
    Filtered q (F.map f) where
  rise := h.rise.map f (map_zero f)
  drop u := by
    change Routed _ (center u (F.map f))
    rw [← eval₂_symbol]
    exact h.drop_symbol.map _ (map_zero _)

end Filtered

/-! ## Gauge conjugation -/

variable {M N : Matrix (Alphabet I C Y) (Alphabet I C Y) R}
    {v w : Alphabet I C Y → R}

theorem center_aff (k : Clock I C Y) (hM : Upper M) (v u : Alphabet I C Y → R) :
    center u (k.aff M v) = k.aff M (M *ᵥ u + v - u) := by
  rw [center, shift_mul_aff _ hM, aff_mul_shift, sub_eq_add_neg]

end OAI.NumberTheory.Transcendence.CurvePeriods.Clock
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_MatOp
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Estimates for the ℓ∞ operator norm on rectangular matrices

The norm here is Mathlib's `Matrix.Norms.Operator`: supremum over rows of
the sum of entrywise norms. The row or column type may be empty.

See also `Matrix.linfty_opNorm_mul` for the rectangular product estimate.
-/

section

noncomputable section

open scoped Matrix Matrix.Norms.Operator Kronecker
open Finset

namespace Matrix

variable {m n p q r s R S : Type*}

variable [Fintype m] [Fintype n] [Fintype p] [Fintype q] {c : ℝ}

section Basic

variable [SeminormedAddCommGroup R] [SeminormedAddCommGroup S]

theorem opNorm_le_iff {A : Matrix m n R} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ i, ∑ j, ‖A i j‖ ≤ c := by
  change ‖A‖₊ ≤ ⟨c, hc⟩ ↔ _
  erw [linfty_opNNNorm_def, Finset.sup_le_iff]
  simp only [mem_univ, forall_const]
  refine forall_congr' fun i => ?_
  constructor
  · intro h
    have h' : (↑(∑ j, ‖A i j‖₊) : ℝ) ≤ c := NNReal.coe_le_coe.mpr h
    rw [NNReal.coe_sum] at h'
    exact h'
  · intro h
    have h' : (↑(∑ j, ‖A i j‖₊) : ℝ) ≤ c := by
      rw [NNReal.coe_sum]
      exact h
    exact NNReal.coe_le_coe.mp h'

theorem row_le_opNorm (A : Matrix m n R) (i : m) :
    ∑ j, ‖A i j‖ ≤ ‖A‖ :=
  (opNorm_le_iff (norm_nonneg _)).mp le_rfl i

theorem entry_le_opNorm (A : Matrix m n R) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ :=
  le_trans (single_le_sum (fun k _ => norm_nonneg (A i k)) (mem_univ j)) (A.row_le_opNorm i)

theorem opNorm_le_card {A : Matrix m n R} (hc : 0 ≤ c) (h : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A‖ ≤ Fintype.card n * c := by
  refine (opNorm_le_iff (by positivity)).mpr (fun i => ?_)
  simpa [nsmul_eq_mul] using sum_le_card_nsmul univ _ c (fun j _ => h i j)

theorem opNorm_mono {A : Matrix m n R} {B : Matrix m n S}
    (h : ∀ i j, ‖A i j‖ ≤ ‖B i j‖) : ‖A‖ ≤ ‖B‖ :=
  (opNorm_le_iff (norm_nonneg _)).mpr fun i =>
    (sum_le_sum fun j _ => h i j).trans (B.row_le_opNorm i)

theorem opNorm_one_le [One R] [NormOneClass R] [DecidableEq m] :
    ‖(1 : Matrix m m R)‖ ≤ 1 := by
  change ‖diagonal (fun _ : m => (1 : R))‖ ≤ 1
  rw [linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => norm_one.le

theorem opNorm_submatrix_le (A : Matrix m n R) (u : p → m) {v : q → n} (hv : Function.Injective v) :
    ‖A.submatrix u v‖ ≤ ‖A‖ := by
  refine (opNorm_le_iff (norm_nonneg _)).mpr fun i => le_trans ?_ (A.row_le_opNorm (u i))
  classical
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (image v univ))
    (fun _ _ _ => norm_nonneg _))
  rw [sum_image hv.injOn]
  exact le_rfl

theorem opNorm_submatrix_equiv (A : Matrix m n R) (u : p ≃ m) (v : q ≃ n) :
    ‖A.submatrix u v‖ = ‖A‖ := by
  refine le_antisymm (A.opNorm_submatrix_le _ v.injective) ?_
  simpa using (A.submatrix u v).opNorm_submatrix_le u.symm v.symm.injective

theorem opNorm_fromRows_le (A : Matrix m n R) (B : Matrix p n R) :
    ‖fromRows A B‖ ≤ max ‖A‖ ‖B‖ := by
  rw [opNorm_le_iff (by positivity)]
  rintro (i | i)
  · exact (A.row_le_opNorm i).trans (le_max_left _ _)
  · exact (B.row_le_opNorm i).trans (le_max_right _ _)

theorem opNorm_fromCols_le (A : Matrix m n R) (B : Matrix m q R) :
    ‖fromCols A B‖ ≤ ‖A‖ + ‖B‖ := by
  rw [opNorm_le_iff (by positivity)]
  intro i
  rw [Fintype.sum_sum_type]
  exact add_le_add (A.row_le_opNorm i) (B.row_le_opNorm i)

theorem opNorm_fromBlocks_le (A : Matrix m n R) (B : Matrix m q R)
    (C : Matrix p n R) (D : Matrix p q R) :
    ‖fromBlocks A B C D‖ ≤ max (‖A‖ + ‖B‖) (‖C‖ + ‖D‖) := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (opNorm_fromRows_le ..).trans
    (max_le_max (opNorm_fromCols_le A B) (opNorm_fromCols_le C D))

theorem opNorm_blockDiagonal_le [DecidableEq p] {A : p → Matrix m n R}
    (hc : 0 ≤ c) (h : ∀ i, ‖A i‖ ≤ c) :
    ‖blockDiagonal A‖ ≤ c := by
  rw [opNorm_le_iff hc]
  rintro ⟨i, k⟩
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (((A k).row_le_opNorm i).trans (h k))
  simp [blockDiagonal_apply, apply_ite (‖·‖)]

end Basic

theorem opNorm_kronecker_le [NonUnitalSeminormedRing R]
    (A : Matrix m n R) (B : Matrix p q R) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (opNorm_le_iff (by positivity)).mpr fun i =>
    le_trans ?_ (mul_le_mul (A.row_le_opNorm i.1) (B.row_le_opNorm i.2)
      (sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => norm_mul_le _ _

end Matrix

namespace OAI.NumberTheory.Transcendence.MatrixApprox

variable {m n R : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup R]
  {A : Matrix m n R} {c : ℝ}

theorem MatSmall.of_op (h : ‖A‖ ≤ Real.exp c) : MatSmall c A :=
  fun i j => (A.entry_le_opNorm i j).trans h

theorem MatSmall.op (h : MatSmall c A) :
    ‖A‖ ≤ Fintype.card n * Real.exp c :=
  Matrix.opNorm_le_card (Real.exp_pos c).le h

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_PolyAction_Bounds
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on substitution matrices

A general rule transports additive and (graded) multiplicative bounds. Consequences
include coefficient ring degree bounds and ultrametric bounds. We also give norm
bounds, via weighted ℓ¹ as well as the scoped norm instance; these bound even sums
of norms on a row.

For perturbation bounds, we include general Lipschitz estimates in `MvPolynomial`.
These compare evaluations with the variables perturbed, paying an extra factor of
the degree. In the matrix case this gives estimates for perturbing the affine
coefficients (or a general substitution).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial
open scoped MvPolynomialNorm

variable {σ τ υ I J : Type*} {R : Type*} {d : ℕ} {B : ℝ}

section Graded

variable [CommSemiring R]

lemma coeff_monoEval_graded (P : (τ →₀ ℕ) → R → Prop)
    (zero : ∀ m, P m 0) (one : P 0 1)
    (add : ∀ {m a b}, P m a → P m b → P m (a + b))
    (mul : ∀ {m n a b}, P m a → P n b → P (m + n) (a * b))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, P (Finsupp.single i 1) (coeff n (f i)))
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) : P m (coeff n (monoEval m f)) := by
  classical
  induction m using Finsupp.induction_single_one generalizing n with
  | zero =>
    rw [monoEval_zero, coeff_one_apply]
    split
    · exact one
    · exact zero _
  | step m i ih =>
    rw [monoEval_add, monoEval_single, pow_one, coeff_mul_apply]
    exact Finset.sum_induction _ _ (fun _ _ => add) (zero _) (fun _ _ => mul (ih _) (hf _ _))

lemma coeff_affine_prop [Fintype σ] (P : R → Prop) (zero : P 0)
    {M : Matrix τ σ R} {b : τ → R} {i : τ}
    (hM : ∀ j, P (M i j)) (hb : P (b i)) (n : σ →₀ ℕ) :
    P (coeff n (affine M b i)) := by
  by_cases h : coeff n (affine M b i) = 0
  · rwa [h]
  rcases (mem_support_affine ..).mp (mem_support_iff.mpr h) with ⟨j, rfl, -⟩|⟨rfl, -⟩
  · simpa using hM j
  · simpa using hb

lemma totalDegree_coeff_monoEval_le {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    (coeff n (monoEval m f)).totalDegree ≤ m.degree * d :=
  coeff_monoEval_graded (fun m a => totalDegree a ≤ m.degree * d)
    (by simp) (by simp)
    (fun ha hb => (totalDegree_add ..).trans (max_le ha hb))
    (fun ha hb => by rw [map_add, add_mul]; exact (totalDegree_mul ..).trans (add_le_add ha hb))
    (fun i n => by simpa using hf i n) m n

lemma totalDegree_subMat_le (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d) (i j) :
    (subMat out inp f i j).totalDegree ≤ (out i).degree * d :=
  totalDegree_coeff_monoEval_le hf _ _

lemma totalDegree_affMat_le [Fintype σ] {k : ℕ}
    {M : Matrix τ σ (MvPolynomial υ R)} {b : τ → MvPolynomial υ R}
    (hM : ∀ i j, (M i j).totalDegree ≤ k)
    (hb : ∀ i, (b i).totalDegree ≤ k)
    (m : Mon τ d) (n : Mon σ d) :
    (affMat d M b m n).totalDegree ≤ d * k :=
  (totalDegree_subMat_le Mon.val Mon.val (f := affine M b)
    (fun i => coeff_affine_prop (fun a => totalDegree a ≤ k) (by simp) (hM i) (hb i)) m n).trans
    (Nat.mul_le_mul_right k m.le)

end Graded

section Seminorm

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] {v : F}

open scoped NNReal

lemma l1_eq_sum_on (v : F) (r : σ → ℝ≥0) [Fintype I]
    (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    l1 v r p = ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) := by
  let e : I ↪ (σ →₀ ℕ) := ⟨idx, hi⟩
  have h : p.support ⊆ Finset.univ.map e := by
    intro m hm
    obtain ⟨i, rfl⟩ := hp m hm
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [l1_apply_of_support_subset v r h, Finset.sum_map]
  rfl

lemma l1_affine (v : F) (r : σ → ℝ≥0) [Fintype σ]
    (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    l1 v r (affine M b i) = (∑ j, v (M i j) * r j) + v (b i) := by
  let idx (x : Option σ) : σ →₀ ℕ := x.elim 0 (Finsupp.single · 1)
  have hi : Function.Injective idx := by
    rintro (_|x) (_|y) h
    · rfl
    · simpa [idx] using h.symm
    · simp [idx] at h
    · exact congrArg some ((Finsupp.single_left_injective (one_ne_zero (α := ℕ))) h)
  rw [l1_eq_sum_on v r idx hi, Fintype.sum_option, add_comm]
  · simp [idx]
  · intro m hm
    rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩
    · exact ⟨some j, rfl⟩
    · exact ⟨none, rfl⟩

lemma seminorm_monoEval_le (h1 : v 1 ≤ 1)
    {a : σ → R} {r : σ → ℝ≥0} (ha : ∀ i, v (a i) ≤ r i)
    (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ radiusWeight r m := by
  induction m using Finsupp.induction_single_one with
  | zero => simpa
  | step m i ih =>
    rw [monoEval_add, monoEval_single, radiusWeight_add, radiusWeight_single, pow_one, pow_one]
    exact (map_mul_le_mul ..).trans (mul_le_mul ih (ha i) (apply_nonneg ..) (radiusWeight_nonneg ..))

lemma seminorm_monoEval_le_pow (h1 : v 1 ≤ 1) (hB : 0 ≤ B)
    {a : σ → R} (ha : ∀ i, v (a i) ≤ B) (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ B ^ m.degree := by
  exact (seminorm_monoEval_le (r := fun _ => ⟨B, hB⟩) h1 ha m).trans_eq
    (radiusWeight_const ⟨B, hB⟩ m)

end Seminorm

section Norm

variable [SeminormedCommRing R]

lemma norm_affine [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    ‖affine M b i‖ = (∑ j, ‖M i j‖) + ‖b i‖ := by
  simp [norm_eq_l1, l1_affine]

lemma norm_eq_sum_on [Fintype I] (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ‖p‖ = ∑ i, ‖coeff (idx i) p‖ := by
  rw [norm_eq_l1]
  simpa using l1_eq_sum_on (SeminormedRing.toRingSeminorm R) 1 idx hi hp

lemma norm_fromCoeffs [Finite σ] (c : Mon σ d → R) :
    ‖fromCoeffs c‖ = ∑ m, ‖c m‖ := by
  rw [norm_eq_sum_on Mon.val Mon.val_injective
    (totalDegree_le_iff_Mon.mp (totalDegree_fromCoeffs c))]
  simp_rw [← coeffVec_apply, coeffVec_fromCoeffs]

lemma sum_norm_affMat_eq [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ = ‖monoEval m.val (affine M b)‖ := by
  rw [← norm_fromCoeffs, fromCoeffs_affMat]

variable [NormOneClass R]

lemma norm_monoEval_le (hB : 0 ≤ B) {a : σ → R}
    (ha : ∀ i, ‖a i‖ ≤ B) (m : σ →₀ ℕ) :
    ‖monoEval m a‖ ≤ B ^ m.degree :=
  seminorm_monoEval_le_pow (v := SeminormedRing.toRingSeminorm R) (by simp) hB ha m

lemma norm_evalVec_le (hB : 1 ≤ B) {a : σ → R} (ha : ∀ i, ‖a i‖ ≤ B) (m : Mon σ d) :
    ‖evalVec d a m‖ ≤ B ^ d :=
  (norm_monoEval_le (zero_le_one.trans hB) ha m.val).trans (pow_le_pow_right₀ hB m.le)

variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}

lemma sum_norm_affMat_le_of_affine (hB : 1 ≤ B)
    (h : ∀ i, ‖affine M b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d := by
  rw [sum_norm_affMat_eq]
  exact norm_evalVec_le hB h m

lemma sum_norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d :=
  sum_norm_affMat_le_of_affine hB (by simpa only [norm_affine]) m

lemma norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ B ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le_of_sum hB h m)

end Norm

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Bounds
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.L_central _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.L_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.act_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.drift_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.drift_yStep _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clock bounds and frame changes

Norm, degree and integral-ring estimates for basic affine operators.

We also establish the filtration bound for frame corrections in loop
models. For power series matrices acting on slow variables from slice
`i`, equal to the identity modulo `X ^ l i`, the joint matrix's `n`th
coefficient lies in filtration `n / l i`. This amounts, after recentering,
to divisibility bounds for translation matrices.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods

open PolyAction
open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm
set_option maxSynthPendingDepth 4

variable {I C Y : Type} [Fintype I] [Fintype C] [Fintype Y]
variable {R V : Type*}

namespace Clock

/-! ## Norm and degree -/

section
variable [SeminormedCommRing R] [NormOneClass R]
variable (k : Clock I C Y) {B : ℝ}
variable {M : Matrix (Alphabet I C Y) (Alphabet I C Y) R} {v : Alphabet I C Y → R}

theorem norm_aff_le_of_sum (hB : 1 ≤ B) (h : ∀ x, (∑ y, ‖M x y‖) + ‖v x‖ ≤ B) :
    ‖k.aff M v‖ ≤ Fintype.card k.Idx * B ^ k.order :=
  Matrix.opNorm_le_card (by positivity) fun d e ↦
    norm_affMat_le_of_sum hB h (Idx.toMon k e) (Idx.toMon k d)

theorem norm_yMat_le (hB : 1 ≤ B) {M : I → Matrix Y Y R} (hM : ∀ i, ‖M i‖ ≤ B) :
    ‖yMat C M‖ ≤ B := by
  classical
  rw [yMat_eq]
  apply Matrix.opNorm_blockDiagonal_le (by positivity)
  intro i
  apply (Matrix.opNorm_fromBlocks_le ..).trans
  rw [norm_zero, norm_zero, add_zero, zero_add]
  exact max_le (Matrix.opNorm_one_le.trans hB) (hM i)

theorem norm_yLift_le (hB : 1 ≤ B) {M : I → Matrix Y Y R} (hM : ∀ i, ‖M i‖ ≤ B) :
    ‖k.yLift M‖ ≤ Fintype.card k.Idx * B ^ k.order := by
  apply norm_aff_le_of_sum _ hB
  intro x
  simpa using ((yMat C M).row_le_opNorm x).trans (norm_yMat_le hB hM)

end

section
variable [CommSemiring R] (k : Clock I C Y)

theorem yLift_graded [DecidableEq I] (P : ℕ → R → Prop)
    (zero : ∀ n, P n 0) (one : P 0 1)
    (add : ∀ {n a b}, P n a → P n b → P n (a + b))
    (mul : ∀ {m n a b}, P m a → P n b → P (m + n) (a * b))
    (mono : ∀ {m n a}, P m a → m ≤ n → P n a)
    (i : I) {M : I → Matrix Y Y R} (hM : ∀ j x y, P (if j = i then 1 else 0) (M j x y)) (d e) :
    P (k.total i) (k.yLift M d e) := by
  classical
  refine mono ?_ (e.total_le i)
  rw [yLift, aff_apply]
  refine coeff_monoEval_graded (fun m ↦ P (totalGrade i m))
    (fun _ ↦ zero _) (by rwa [map_zero]) (fun h ↦ add h)
    (fun h h' ↦ by rw [map_add]; exact mul h h') ?_ _ _
  intro x
  refine coeff_affine_prop (P _) (zero _) ?_ (zero _)
  intro y
  rw [yMat_eq, Matrix.blockDiagonal_apply]
  split
  · rcases x with ⟨c | z, j⟩ <;> rcases y with ⟨c' | z', j'⟩
    · rw [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      split
      · exact mono one (Nat.zero_le _)
      · exact zero _
    · exact zero _
    · exact zero _
    · rw [totalGrade_single]; exact hM j z z'
  · exact zero _

open MvPolynomial

variable {v : Alphabet I C Y → MvPolynomial V R} {D : ℕ}

theorem degree_aff_le {M : Matrix (Alphabet I C Y) (Alphabet I C Y) (MvPolynomial V R)}
    (hM : ∀ x y, (M x y).totalDegree ≤ D) (hv : ∀ x, (v x).totalDegree ≤ D) (d e) :
    (k.aff M v d e).totalDegree ≤ k.order * D :=
  totalDegree_affMat_le hM hv (Idx.toMon k e) (Idx.toMon k d)

end

/-! ## Integrality -/

end Clock

/-! ## Frame corrections -/

namespace Clock

variable [CommRing R]

section
variable {S : Type*} [CommRing S] [Algebra R S] {m n p : Type*} [Fintype n]

theorem matrix_linear_mul (f : S →ₗ[R] R) (A : Matrix m n R) (B : Matrix n p S) :
    (A.map (algebraMap R S) * B).map f = A * B.map f :=
  Matrix.ext fun i j ↦ by
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, ← Algebra.smul_def, map_smul,
      smul_eq_mul]

theorem matrix_mul_linear (f : S →ₗ[R] R) (A : Matrix m n S) (B : Matrix n p R) :
    (A * B.map (algebraMap R S)).map f = A.map f * B := by
  apply Matrix.transpose_injective
  rw [← Matrix.transpose_map, Matrix.transpose_mul, ← Matrix.transpose_map,
    matrix_linear_mul, Matrix.transpose_mul, Matrix.transpose_map]

theorem center_linear {a b : Clock I C Y} (f : S →ₗ[R] R)
    (u : Alphabet I C Y → R) (F : Matrix b.Idx a.Idx S) :
    center u (F.map f) = (center (algebraMap R S ∘ u) F).map f := by
  have h : -(algebraMap R S ∘ u) = algebraMap R S ∘ (-u) :=
    funext fun x ↦ (map_neg (algebraMap R S) (u x)).symm
  rw [center, center, h, ← shift_map, ← shift_map, matrix_mul_linear, matrix_linear_mul]

end

section
variable (k : Clock I C Y)
    {M : Matrix (Alphabet I C Y) (Alphabet I C Y) R}
    {v : Alphabet I C Y → R} {z : R} {i : I}

omit [Fintype I] [Fintype C] [Fintype Y] in
theorem dvd_monoEval (h : ∀ x, x.2 = i → z ∣ v x) (c : C) (d : Mon I C Y) :
    z ^ flag i c d ∣ monoEval d v := by
  classical
  induction d using Finsupp.induction_single_one with
  | zero => simp
  | step d x ih =>
    rw [map_add, flag_single, pow_add, monoEval_add, monoEval_single, pow_one]
    apply mul_dvd_mul ih
    split
    · rename_i hx
      rw [pow_one]
      apply h
      rcases x with ⟨c' | y, _⟩
      · exact hx.1
      · exact hx
    · rw [pow_zero]; exact one_dvd _

theorem dvd_shift (h : ∀ x, x.2 = i → z ∣ v x) (c : C) (d e : k.Idx) :
    z ^ (flag i c e.val - flag i c d.val) ∣ k.shift v d e := by
  by_cases hle : d.val ≤ e.val
  · have hf := congrArg (flag i c) (tsub_add_cancel_of_le hle)
    rw [map_add] at hf
    have : flag i c e.val - flag i c d.val = flag i c (e.val - d.val) := by omega
    rw [this, shift_apply]
    exact dvd_mul_of_dvd_right (dvd_monoEval h c _) _
  · rw [shift_eq_zero _ _ hle]
    exact dvd_zero _

theorem dvd_aff (hM : Upper M) (h : ∀ x, x.2 = i → z ∣ v x) (c : C) (d e : k.Idx) :
    z ^ (flag i c e.val - flag i c d.val) ∣ k.aff M v d e := by
  have : k.aff M v = k.aff M 0 * k.shift v := by rw [aff_mul_shift, zero_add]
  rw [this, Matrix.mul_apply]
  apply Finset.dvd_sum
  intro f _
  by_cases h0 : k.aff M 0 d f = 0
  · rw [h0, zero_mul]; exact dvd_zero _
  have hf : flag i c f.val ≤ flag i c d.val := aff_zero_drop k hM h0 i c
  apply dvd_mul_of_dvd_right
  exact (pow_dvd_pow z (Nat.sub_le_sub_left hf _)).trans (dvd_shift k h c f e)

variable [DecidableEq Y]

theorem dvd_center_yLift {M : I → Matrix Y Y R} (h : ∀ x y, z ∣ (M i - 1) x y)
    (u : Alphabet I C Y → R) (c : C) (d e : k.Idx) :
    z ^ (flag i c e.val - flag i c d.val) ∣ center u (k.yLift M) d e := by
  classical
  rw [yLift, center_aff k (yMat_upper _), add_zero]
  refine dvd_aff k (yMat_upper _) ?_ c d e
  intro x hx
  have : yMat C M *ᵥ u - u = (yMat C M - yMat C (fun _ ↦ 1)) *ᵥ u := by
    rw [Matrix.sub_mulVec, yMat_one, Matrix.one_mulVec]
  rw [this]
  apply Finset.dvd_sum
  intro y _
  apply dvd_mul_of_dvd_left
  beta_reduce
  rw [Matrix.sub_apply, yMat_eq, yMat_eq, Matrix.blockDiagonal_apply, Matrix.blockDiagonal_apply]
  split
  · rw [hx]
    rcases x with ⟨c' | v, j⟩ <;> rcases y with ⟨c'' | w, j'⟩
    · simp
    · simp
    · simp
    · exact h v w
  · simp

end

open PowerSeries

/-- Frame correction filtration. -/
theorem filtered_yLift_coeff [DecidableEq Y] (k : Clock I C Y)
    {M : I → Matrix Y Y (PowerSeries R)} {l : I → ℕ} (hl : ∀ i, 0 < l i)
    (h : ∀ i x y, X ^ l i ∣ (M i - 1) x y) (n : ℕ) :
    Filtered (fun i ↦ n / l i) ((k.yLift M).map (coeff n)) where
  rise := (aff_rise k (yMat_upper M) 0).map _ (map_zero _)
  drop u := by
    change Routed _ (center u _)
    rw [center_linear]
    intro d e hne i c
    by_contra hle
    apply hne
    rw [Matrix.map_apply]
    have hd := dvd_center_yLift k (h i) (algebraMap R (PowerSeries R) ∘ u) c d e
    rw [← pow_mul, Nat.mul_comm, X_pow_dvd_iff] at hd
    apply hd n
    rw [← Nat.div_lt_iff_lt_mul (hl i)]
    beta_reduce at hle
    omega

end Clock
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Core_Growth
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pace estimates

Some asymptotics as `L` increases, and as the integer parameters vary in
the fast filter with fixed L. Includes estimates on the seed dimensions,
degree allowances, etc. where divisibility removes rounding errors.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open Filter Topology Asymptotics

namespace Pace

/-! ## Outer limits and design parameters -/

theorem tendsto_m : Tendsto m atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))

theorem pow_little_m (k : ℕ) :
    (fun L : ℕ => (L : ℝ)^k) =o[atTop] fun L => (m L : ℝ) := by
  simpa only [m, Nat.cast_pow, Nat.cast_ofNat] using
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k (by norm_num : 1 < (2:ℝ)))

theorem pow_le_m (k : ℕ) (c : ℝ) :
    ∀ᶠ L : ℕ in atTop, c * (L : ℝ)^k ≤ (m L : ℝ) := by
  filter_upwards [((pow_little_m k).const_mul_left c).eventuallyLE] with L h
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  exact (le_abs_self _).trans h

theorem pow_le_m_nat (k c : ℕ) :
    ∀ᶠ L : ℕ in atTop, c * L^k ≤ m L := by
  filter_upwards [pow_le_m k c] with L h
  exact_mod_cast h

theorem lam_pos (L : ℕ) : 0 < lam L := by
  unfold lam; positivity

theorem lam_le_one (L : ℕ) : lam L ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem lam_small (k : ℕ) :
    Tendsto (fun L => lam L * (m L : ℝ)^k) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun L => mul_nonneg (lam_pos L).le (by positivity)) _
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_m).inv_tendsto_atTop
  filter_upwards [eventually_ge_atTop (k+1)] with L h
  change lam L * (m L : ℝ)^k ≤ (m L : ℝ)⁻¹
  simp only [lam, m, Nat.cast_pow, Nat.cast_ofNat]
  rw [inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), ← pow_succ, ← pow_mul, sq L]
  apply pow_le_pow_right₀ (by norm_num)
  gcongr

theorem R_pos {L : ℕ} (h : 0 < L) : 0 < R L := pow_pos h _

theorem r_pos {L : ℕ} (h : 0 < L) : 0 < r L := pow_pos h _

theorem K_eq (L s : ℕ) : K L s = 2 ^ Kbits L s := rfl

theorem Kbits_upper : ∀ᶠ L in atTop, ∀ s ≤ depth L,
    Kbits L s * r L ≤ 4 * m L * L^2 := by
  filter_upwards [pow_le_m_nat 5 2, pow_le_m_nat 34 2, eventually_ge_atTop 1] with L h₁ h₂ h s hs
  have hb : (1 + s * (L * R L)) * r L ≤ m L := by
    calc
      _ ≤ (1 + depth L * (L * R L)) * r L := by gcongr
      _ = L^5 + L^34 := by unfold depth R r; ring
      _ ≤ _ := by omega
  rw [Kbits, add_assoc, add_mul]
  calc
    _ ≤ 3 * m L * L^2 + m L := Nat.add_le_add (Nat.div_mul_le_self ..) hb
    _ ≤ 3 * m L * L^2 + m L * L^2 := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (pow_pos h _)) _
    _ = _ := by ring

/-! ## Inner scales -/

variable {L : ℕ} (p : Pace L)

theorem T_le_w (i : Samples L) : p.T ≤ p.w i :=
  (Nat.le_self_pow (by decide : 10 ≠ 0) _).trans (p.w_lb i)

theorem T_le_D (i : Samples L) : p.T ≤ p.D i :=
  (Nat.le_self_pow (by decide : 10 ≠ 0) _).trans (p.D_lb i)

theorem D_le_N (i : Samples L) : p.D i ≤ p.N := by
  rw [← p.N_eq i]
  exact Nat.le_mul_of_pos_left _ (p.w_pos _)

theorem wD (i : Samples L) : (p.w i : ℝ) * p.D i = p.N := by
  exact_mod_cast p.N_eq i

theorem light_mul : p.light * p.T = p.N :=
  div_mul_cancel₀ _ (by have := p.T_pos; positivity)

theorem light_pos : 0 < p.light := div_pos (by exact_mod_cast p.N_pos) (by exact_mod_cast p.T_pos)

theorem D_light (i : Samples L) : (p.T : ℝ) * p.D i ≤ p.light := by
  apply (mul_le_mul_iff_left₀ (by exact_mod_cast p.T_pos : 0 < (p.T:ℝ))).mp
  rw [p.light_mul]
  rw [mul_right_comm, ← p.wD i]
  have h : p.T * p.T ≤ p.w i :=
    le_trans (by rw [← sq]; exact Nat.pow_le_pow_right p.T_pos (by decide)) (p.w_lb i)
  exact_mod_cast Nat.mul_le_mul_right (p.D i) h

theorem D_le_light (i : Samples L) : (p.D i : ℝ) ≤ p.light :=
  le_trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast p.T_pos)) (p.D_light i)

theorem T_le_light : (p.T : ℝ) ≤ p.light :=
  (Nat.cast_le.mpr (p.T_le_D 0)).trans (p.D_le_light _)

theorem light_ge_one : 1 ≤ p.light := le_trans (by exact_mod_cast p.T_pos) p.T_le_light

theorem tendsto_w (i : Samples L) : Tendsto (fun p => p.w i) (fast L) atTop :=
  tendsto_atTop_mono (fun p => p.T_le_w _) (tendsto_T _)

theorem tendsto_D (i : Samples L) : Tendsto (fun p => p.D i) (fast L) atTop :=
  tendsto_atTop_mono (fun p => p.T_le_D _) (tendsto_T _)

theorem tendsto_N (L : ℕ) : Tendsto N (fast L) atTop :=
  tendsto_atTop_mono (fun p => p.D_le_N _) (tendsto_D 0)

theorem tendsto_light (L : ℕ) : Tendsto light (fast L) atTop :=
  tendsto_atTop_mono (fun p => p.T_le_light) (tendsto_natCast_atTop_atTop.comp (tendsto_T _))

theorem eventually_dvd (L : ℕ) {d : ℕ} (h : 0 < d) :
    ∀ᶠ p in fast L, ∀ i, d ∣ p.D i := by
  filter_upwards [(tendsto_T L).eventually_ge_atTop d] with p hp
  exact p.div h.ne' hp

theorem little_fast {f g : Pace L → ℝ} (hn : ∀ p, 0 ≤ f p)
    (h : ∀ p, (p.T : ℝ) * f p ≤ g p) : f =o[fast L] g := by
  rw [isLittleO_iff_nat_mul_le]
  intro n
  filter_upwards [(tendsto_T L).eventually_ge_atTop n] with p hp
  rw [Real.norm_of_nonneg (hn p)]
  exact le_trans (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (hn p)) (h p))
    (le_abs_self _)

theorem D_little_light (i : Samples L) :
    (fun p => (p.D i : ℝ)) =o[fast L] light :=
  little_fast (fun _ => Nat.cast_nonneg _) (fun p => p.D_light i)

theorem light_little (L : ℕ) : light =o[fast L] fun p => (p.N : ℝ) :=
  little_fast (fun p => p.light_pos.le) (fun p => by rw [mul_comm, light_mul])

theorem const_little_light (L : ℕ) (c : ℝ) : (fun _ => c) =o[fast L] light :=
  isLittleO_const_left.mpr (Or.inr (tendsto_atTop_mono (fun _ => le_abs_self _) (tendsto_light L)))

theorem log_N_little (L : ℕ) : (fun p => Real.log p.N) =o[fast L] light := by
  apply IsBigO.trans_isLittleO _
    ((Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_light L)).const_mul_left 2)
  apply isBigO_of_le
  intro p
  rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast p.N_pos))]
  apply le_trans _ (le_abs_self _)
  change Real.log p.N ≤ 2 * Real.log p.light
  rw [two_mul, ← Real.log_mul p.light_pos.ne' p.light_pos.ne']
  exact Real.log_le_log (by exact_mod_cast p.N_pos) (by
    rw [← light_mul]
    exact mul_le_mul_of_nonneg_left p.T_le_light p.light_pos.le)

theorem little_light_bound {f : Pace L → ℝ} (h : f =o[fast L] light)
    {c : ℝ} (hc : 0 < c) : ∀ᶠ p in fast L, f p ≤ c * p.light := by
  filter_upwards [h.bound hc] with p hp
  rw [Real.norm_of_nonneg p.light_pos.le] at hp
  exact (le_abs_self _).trans hp

/-! ## Sub-light costs

A convenient way to compose dimension and height estimates of the
form exp(o(light)).
-/

namespace Sublight

variable {f g : Pace L → ℝ}

theorem bound (hf : Sublight f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in fast L, f p ≤ Real.exp (ε * p.light) := by
  filter_upwards [hf ε hε] with p hp
  exact (le_abs_self _).trans hp

theorem bound_one (hf : Sublight f) :
    ∀ᶠ p in fast L, f p ≤ Real.exp p.light := by
  simpa only [one_mul] using hf.bound zero_lt_one

theorem mono' (hf : Sublight f) (h : ∀ᶠ p in fast L, |g p| ≤ f p) : Sublight g := by
  intro ε hε
  filter_upwards [hf.bound hε, h] with p hf hg
  exact hg.trans hf

theorem mono (hf : Sublight f) (hn : ∀ p, 0 ≤ g p) (h : ∀ p, g p ≤ f p) : Sublight g :=
  hf.mono' (Eventually.of_forall fun p => (abs_of_nonneg (hn p)).trans_le (h p))

theorem congr (hf : Sublight f) (h : ∀ p, f p = g p) : Sublight g :=
  (funext h) ▸ hf

theorem exp (h : f =o[fast L] light) : Sublight (fun p => Real.exp (f p)) := by
  intro ε hε
  filter_upwards [little_light_bound h hε] with p hp
  simpa only [Real.abs_exp] using Real.exp_le_exp.mpr hp

theorem const (c : ℝ) : Sublight (fun _ : Pace L => c) :=
  (exp (const_little_light L |c|)).mono'
    (Eventually.of_forall fun _ => le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))

theorem mul (hf : Sublight f) (hg : Sublight g) : Sublight (fun p => f p * g p) := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε), hg _ (half_pos hε)] with p hp hq
  rw [abs_mul]
  apply le_trans (mul_le_mul hp hq (abs_nonneg _) (Real.exp_pos _).le)
  rw [← Real.exp_add, ← add_mul, add_halves]

theorem abs_max (hf : Sublight f) (hg : Sublight g) :
    Sublight (fun p => max |f p| |g p|) := by
  intro ε hε
  filter_upwards [hf _ hε, hg _ hε] with p hp hq
  rw [abs_of_nonneg (by positivity : 0 ≤ max |f p| |g p|)]
  exact max_le hp hq

theorem add (hf : Sublight f) (hg : Sublight g) : Sublight (fun p => f p + g p) := by
  apply ((const 2).mul (hf.abs_max hg)).mono'
  exact Eventually.of_forall fun p => le_trans (abs_add_le ..) (by
    rw [two_mul]; exact add_le_add (le_max_left ..) (le_max_right ..))

theorem pow (hf : Sublight f) (k : ℕ) : Sublight (fun p => f p ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using const (L := L) 1
  | succ _ ih => simpa only [pow_succ] using ih.mul hf

theorem const_pow {n : Pace L → ℕ} (h : (fun p => (n p : ℝ)) =o[fast L] light) (c : ℝ) :
    Sublight (fun p => c ^ n p) := by
  apply (exp (h.const_mul_left |c|)).mono'
  refine Eventually.of_forall fun p => ?_
  rw [abs_pow, mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_trans (le_add_of_nonneg_right zero_le_one)
    (Real.add_one_le_exp _)) _

theorem nat_mono {n : Pace L → ℕ} {g : Pace L → ℕ} (h : Sublight (fun p => (n p : ℝ)))
    (b : ∀ p, g p ≤ n p) : Sublight (fun p => (g p : ℝ)) :=
  h.mono (fun _ => Nat.cast_nonneg _) (fun p => Nat.cast_le.mpr (b p))

end Sublight

theorem N_sublight (L : ℕ) : Sublight (fun p : Pace L => (p.N : ℝ)) :=
  (Sublight.exp (log_N_little L)).congr fun p => Real.exp_log (by exact_mod_cast p.N_pos)

end Pace

/-! ## Rounding and growth -/

namespace Seed

open Pace
variable {L : ℕ} (p : Pace L)

/-! ## Seed dimensions -/

theorem slowLen_little_light (i : Samples L) :
    (fun p => (slowLen p i : ℝ)) =o[fast L] light := by
  simpa only [slowLen, Nat.cast_mul] using (D_little_light i).const_mul_left (↑(m L ^ 100) : ℝ)

/-! ## Heights -/

end Seed
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_MaskCost
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inl _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inr _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Growth costs for exchange

The buffer price has linear exponent `lam^20 * N` in gate
amplification; as a mere dimension the buffer is cheap. The clock
dimensions and costs of fixed affine gauges are also cheap.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Clock Asymptotics Filter
open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxSynthPendingDepth 4

/-! ## Buffer -/

variable {L : ℕ}

theorem M_le (p : Pace L) : (M p : ℝ) ≤ lam L ^ 20 * p.N :=
  Nat.floor_le (mul_nonneg (pow_nonneg (lam_pos L).le _) (Nat.cast_nonneg _))

theorem M_le_N (p : Pace L) : M p ≤ p.N :=
  Nat.cast_le (α := ℝ) |>.mp ((M_le p).trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (pow_le_one₀ (lam_pos L).le (lam_le_one L))))

theorem sublight_M (L : ℕ) : Sublight (fun p : Pace L ↦ (M p : ℝ)) :=
  (N_sublight L).nat_mono M_le_N

theorem M_eq (L : ℕ) : ∀ᶠ p in fast L, (M p : ℝ) = lam L ^ 20 * p.N := by
  let d := ((2 : ℕ) ^ (L ^ 2)) ^ 20
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [eventually_dvd L hd] with p hp
  have dvd : d ∣ p.N := by rw [← p.N_eq 0]; exact dvd_mul_of_dvd_right (hp 0) _
  have he : ((p.N / d : ℕ) : ℝ) = lam L ^ 20 * p.N := by
    rw [Nat.cast_div_charZero dvd, lam, inv_pow, div_eq_inv_mul]
    simp [d]
  rw [M, ← he, Nat.floor_natCast]

theorem tendsto_M (L : ℕ) : Tendsto M (fast L) atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp (tendsto_N L)).const_mul_atTop (pow_pos (lam_pos L) 20))

/-! ## Clock sizes -/

variable {Y : Type}

namespace LightMask

variable {k : Pace L → StageClock L Y}

theorem of_total (h : ∀ i, (fun p ↦ ((k p).total i : ℝ)) =o[fast L] light) :
    LightMask k := by
  unfold LightMask
  simp only [order, Nat.cast_sum]
  convert IsLittleO.sum (s := Finset.univ)
    (A := fun i p ↦ ((k p).total i : ℝ)) (fun i _ ↦ h i) using 1
  all_goals try with_reducible_and_instances rfl
  funext p
  simp only [Finset.sum_apply]

theorem card [Fintype Y] (h : LightMask k) :
    Sublight (fun p ↦ (Fintype.card (k p).Idx : ℝ)) := by
  have hs : Sublight (fun p ↦ ((k p).order : ℝ)) :=
    (Sublight.exp h).mono (fun _ ↦ Nat.cast_nonneg _) fun _ ↦
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine Sublight.nat_mono ?_ (fun p ↦ Idx.card_le _)
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  exact (hs.add (Sublight.const 1)).pow _

end LightMask

theorem light_aMask (L : ℕ) (Y : Type) : LightMask (fun p : Pace L ↦ aMask p Y) := by
  apply LightMask.of_total
  intro i
  simpa only [aMask, Nat.cast_add, Nat.cast_mul] using
    (slowLen_little_light i).add ((D_little_light i).const_mul_left (m L : ℝ))

/-! ## Fixed affine substitution costs -/

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Frames_Spec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frame transfer

From convergence for rational test systems twisted by comparisons, deduce
the joint subspace property with *arbitrary* test forms over the fields
generated by those comparisons. Our statement is uniform in the marked
places and descends no ground-field extensions itself.

We also introduce the local comparison matrices (extended at finite places
by the identity) so that the formula for Betti tests is uniform.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith NumberField Matrix
open scoped Classical Kronecker

variable {K : Type} [Field K] [NumberField K]
  {n m : Type} [Fintype n] [Fintype m]
  (i : RootI K)

namespace CmpFamily
variable (A : CmpFamily K)

lemma entry_mem {c : Comparison K n} (h : A.mem c) (v : Place K) (j k : n) :
    c.here i v j k ∈ A.field i v :=
  IntermediateField.subset_adjoin _ _ ⟨n, _, c, h, j, k, rfl⟩

end CmpFamily

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Quotient
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Quotient filtration

Construction of a quotient test family, additive for determinant
cost, preserving coefficient fields. We choose pivots on the kernel
and adjust all rows modulo pivots.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

variable {A : Tests K L V} {E : IntermediateField K L}


/-- Coordinates of an E-valued form in an E-valued basis also lie in E. -/
lemma repr_mem [Fintype J] (b : Basis J L (V →ₗ[K] L))
    (hb : ∀ j x, b j x ∈ E) {ℓ : V →ₗ[K] L} (hℓ : ∀ x, ℓ x ∈ E) (j : J) :
    b.repr ℓ j ∈ E := by
  let inc := Algebra.linearMap E L
  have hinj : Injective inc := (algebraMap E L).injective
  obtain ⟨p,hp⟩ := inc.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let P := inc.comp p
  have hfix (x : L) (hx : x ∈ E) : P x = x :=
    congrArg inc (DFunLike.congr_fun hp (⟨x,hx⟩ : E))
  have hm (x y : L) (hy : y ∈ E) : P (x * y) = P x * y := by
    rw [mul_comm x, mul_comm (P x)]
    exact map_smul P (⟨y,hy⟩ : E) x
  let c := fun j => P (b.repr ℓ j)
  have hc : ∑ i, c i • b i = ℓ := by
    ext x
    have hx := congrArg P (DFunLike.congr_fun (b.sum_repr ℓ) x)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_sum, hfix _ (hℓ x)] at hx ⊢
    exact (Finset.sum_congr rfl (fun i _ => (hm _ _ (hb i x)).symm)).trans hx
  have := b.repr_sum_self c
  rw [hc] at this
  rw [congrFun this j]
  exact (p _).prop

lemma Pulls.spans {B : Tests K L W} {f : V →ₗ[K] W} (h : A.Pulls B f)
    (hB : B.Spans) (hf : Injective f) : A.Spans := by
  refine top_unique ((hB.comp hf).ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨j,rfl⟩
  have : A.flag (B.wt j) ≤ Submodule.span L (Set.range A.row) :=
    flag_le_iff.mpr fun i _ => Submodule.subset_span ⟨i,rfl⟩
  exact this (h j)

lemma pulls_left (A B : Tests K L V) : (A.append B).Pulls A LinearMap.id :=
  fun i => (A.append B).row_mem_flag (Sum.inl i)

lemma pulls_right (A B : Tests K L V) : (A.append B).Pulls B LinearMap.id :=
  fun i => (A.append B).row_mem_flag (Sum.inr i)

lemma Pulls.append {B C : Tests K L W} {f : V →ₗ[K] W} (h : A.Pulls B f) (k : A.Pulls C f) :
    A.Pulls (B.append C) f := by
  rintro (i|i)
  · exact h i
  · exact k i

variable [Fintype J] {f : V →ₗ[K] W} {r : J → A.ι}

private lemma residual [FiniteDimensional K V] (hA : A.Spans) (hE : A.DefinedOver E)
    (hf : Surjective f) (hr : (A.restrict (LinearMap.ker f)).Optimal r) :
    ∃ B : Tests K L W, B.Spans ∧ B.DefinedOver E ∧ A.Pulls B f ∧
      ((A.sub r).append (B.comp f)).Pulls A LinearMap.id := by
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let U := LinearMap.ker f
  let res := pre L U.subtype
  let b := hr.isBasis.basis
  let lift := b.constr L (A.row ∘ r)
  have hL (ℓ) : res (lift ℓ) = ℓ := by
    have : res.comp lift = LinearMap.id := by
      refine b.ext fun j => ?_
      rw [LinearMap.comp_apply, show lift (b j) = A.row (r j) from Basis.constr_basis _ _ _ _]
      exact (hr.isBasis.basis_apply j).symm
    exact DFunLike.congr_fun this ℓ
  let R := LinearMap.id - lift.comp res
  have hR (ℓ) : res (R ℓ) = 0 := by
    change res (ℓ - lift _) = 0
    rw [map_sub, hL, sub_self]
  let q := (pre L g).comp R
  have hq (ℓ) : (q ℓ).comp f = ℓ - lift (res ℓ) := by
    ext x
    have hm : g (f x) - x ∈ U := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, ← LinearMap.comp_apply, hg, LinearMap.id_apply, sub_self]
    have hm' : R ℓ (g (f x) - x) = 0 :=
      DFunLike.congr_fun (hR ℓ) ⟨_,hm⟩
    rw [map_sub, sub_eq_zero] at hm'
    exact hm'
  have hflag (j) : lift (res (A.row j)) ∈ (A.sub r).flag (A.wt j) := by
    unfold lift
    rw [Basis.constr_apply_fintype]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    by_cases hi : b.equivFun (res (A.row j)) i = 0
    · rw [hi, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (row_mem_flag_of_le (A := A.sub r) (i := i) (hr.wt_le hi))
  let B : Tests K L W :=
    { ι := A.ι
      row := q ∘ A.row
      wt := A.wt }
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · change Submodule.span L (Set.range (q ∘ A.row)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, hA, Submodule.map_top]
    apply LinearMap.range_eq_top.mpr
    intro ℓ
    refine ⟨ℓ.comp f, pre_injective L hf ?_⟩
    have hm : res (ℓ.comp f) = 0 := by
      ext x
      change ℓ (f x.val) = 0
      rw [LinearMap.mem_ker.mp x.prop, map_zero]
    rw [pre_apply, hq, hm, map_zero, sub_zero]
    rfl
  · intro j y
    change A.row j (g y) - lift (res (A.row j)) (g y) ∈ E
    apply E.sub_mem (hE _ _)
    unfold lift
    rw [Basis.constr_apply_fintype, LinearMap.sum_apply]
    have hb (i) (x) : b i x ∈ E := by
      rw [show b i = _ from hr.isBasis.basis_apply i]
      exact hE _ _
    refine E.sum_mem fun i _ => ?_
    exact E.mul_mem (repr_mem b hb (ℓ := res (A.row j)) (fun x => hE j x) i) (hE (r i) _)
  · intro j
    change (q (A.row j)).comp f ∈ A.flag (A.wt j)
    rw [hq]
    exact Submodule.sub_mem _ (A.row_mem_flag _) ((A.pulls_sub r).mem (hflag j))
  · intro j
    have he : A.row j = (q (A.row j)).comp f + lift (res (A.row j)) := by
      rw [hq, sub_add_cancel]
    change A.row j ∈ _
    rw [he]
    exact Submodule.add_mem _ (((A.sub r).append (B.comp f)).row_mem_flag (Sum.inr j))
      (((A.sub r).pulls_left (B.comp f)).mem (hflag j))

/-- A quotient with additive cost and over the same coefficients. -/
lemma exists_quotient [FiniteDimensional K V] [FiniteDimensional K W]
    (hA : A.Spans) (hE : A.DefinedOver E) (hf : Surjective f) :
    ∃ B : Tests K L W, B.Spans ∧ B.DefinedOver E ∧ A.Pulls B f ∧
      (A.restrict (LinearMap.ker f)).cost + B.cost = A.cost := by
  obtain ⟨r,hr⟩ := (hA.restrict (LinearMap.ker f)).exists_optimal
  obtain ⟨B,hB,hBE,hAB,hC⟩ := residual hA hE hf hr
  refine ⟨B,hB,hBE,hAB, le_antisymm (hAB.cost_surjective hA hB hf) ?_⟩
  obtain ⟨s,hs⟩ := hB.exists_optimal
  let T := (A.sub r).append ((B.sub s).comp f)
  have hp : T.Pulls A LinearMap.id := by
    have h1 : T.Pulls (A.sub r) LinearMap.id := pulls_left _ _
    have h2 : T.Pulls ((B.sub s).comp f) LinearMap.id := pulls_right _ _
    have h3 : T.Pulls (B.comp f) LinearMap.id := Pulls.of_comp
      ((h2.trans ((B.sub s).pulls_comp f)).trans hs.pulls)
    exact (h1.append h3).trans hC
  have hT := hp.spans hA injective_id
  apply le_trans (hp.cost_id hT hA)
  let e : Fin (finrank K f.ker) ⊕ Fin (finrank K W) ≃ T.ι := Equiv.refl _
  let : Fintype T.ι := Fintype.ofEquiv _ e
  have hc : Fintype.card T.ι = finrank K V := (Fintype.card_congr e).symm.trans (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      ← f.finrank_range_add_finrank_ker, LinearMap.range_eq_top.mpr hf, finrank_top, add_comm])
  exact le_of_eq (calc
    T.cost = ∑ i, T.wt i := hT.cost_eq_sum hc
    _ = ∑ i, T.wt (e i) := (e.sum_comp T.wt).symm
    _ = (∑ i, A.wt (r i)) + ∑ i, B.wt (s i) :=
      Fintype.sum_sum_type (Sum.elim (A.wt ∘ r) (B.wt ∘ s))
    _ = _ := congrArg₂ (· + ·) hr.sum_eq hs.sum_eq)

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Results
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.mat_compound _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometry assembly interface

Assembly interface for results needed upstream in the proof of the
curve-period subspace theorem (e.g. for the reduction to hyperplanes).
Along with this go the local and height APIs (direct imports).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Filter Module
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d : Type}


/-! ## Exterior powers -/

section
variable {L : Type} [Field L]

variable [Fintype d]

lemma compoundBasis_apply (k : ℕ) (b : Basis d L (d → L)) (I : Set.powersetCard d k) :
    compoundBasis k b I = ((basisMat b).compound k).col I := by
  simp [compoundBasis]

lemma basisMat_compoundBasis (k : ℕ) (b : Basis d L (d → L)) :
    basisMat (compoundBasis k b) = (basisMat b).compound k := by
  ext i j
  exact congrFun (compoundBasis_apply k b j) i
end

namespace BasisSystem
variable [Fintype d]

lemma matrix_compound (B : BasisSystem S d) (k : ℕ) (v) :
    (B.compound k).matrix v = (B.matrix v).compound k := rfl

lemma wt_compound (B : BasisSystem S d) (k : ℕ) (v) (I) :
    (B.compound k).wt v I = ∑ i ∈ I.val, B.wt v i := rfl

end BasisSystem

/-! ## Assembly interface -/

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Cost
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Global cost calculus

Cost comparisons under filtered linear maps, quotients and
restriction to a chart on a subspace.
Every test system admits a square replacement (a `BasisSystem`)
with identical filtration.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function Filter Arith
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K}
  {d e : Type}

namespace TestSystem

variable {A : TestSystem S d} {B : TestSystem S e}
  {E : LocalCoeff S}

lemma DefinedOver.comp (h : B.DefinedOver E) (f : (d → K) →ₗ[K] (e → K)) (hf : Injective f) :
    (B.comp f hf).DefinedOver E :=
  fun v => (h v).comp f

lemma pulls_comp (B : TestSystem S e) (f : (d → K) →ₗ[K] (e → K)) (hf : Injective f) :
    (B.comp f hf).Pulls B f :=
  fun v => (B.test v).pulls_comp f


lemma cost_bot (A : TestSystem S d) : A.cost ⊥ = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  rw [(A.spans v).cost_bot,mul_zero]

section
variable [Finite d]

lemma cost_top (A : TestSystem S d) :
    A.cost ⊤ = ∑ v, v.val.weight * (A.test v).cost := by
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [(A.spans v).cost_top]

lemma cost_comp (B : TestSystem S e) (f : (d → K) →ₗ[K] (e → K))
    (hf : Injective f) (U : Submodule K (d → K)) :
    (B.comp f hf).cost U = B.cost (U.map f) := by
  refine Finset.sum_congr rfl fun v _ => ?_
  change _ * ((B.test v).comp (f.comp U.subtype)).cost = _
  rw [(B.spans v).cost_comp (f := f.comp U.subtype) (hf.comp U.subtype_injective),
    LinearMap.range_comp, Submodule.range_subtype]

lemma cost_comp_top (B : TestSystem S e) (f : (d → K) →ₗ[K] (e → K)) (hf : Injective f) :
    (B.comp f hf).cost ⊤ = B.cost (LinearMap.range f) := by
  rw [cost_comp, Submodule.map_top]

/-- Filtered map defined on a subspace. -/
lemma cost_flag {U : Submodule K (d → K)} {f : U →ₗ[K] (e → K)}
    (h : ∀ v, ((A.test v).restrict U).Pulls (B.test v) f) :
    A.cost ((LinearMap.ker f).map U.subtype) + B.cost (LinearMap.range f) ≤ A.cost U := by
  unfold cost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.val.weight_pos.le
  have hi : Injective (U.subtype ∘ₗ (LinearMap.ker f).subtype) :=
    U.subtype_injective.comp (LinearMap.ker f).subtype_injective
  have hc := (A.spans v).cost_comp (V := LinearMap.ker f)
    (f := U.subtype ∘ₗ (LinearMap.ker f).subtype) hi
  rw [LinearMap.range_comp, Submodule.range_subtype] at hc
  rw [← hc]
  exact (h v).cost_ker_range ((A.spans v).restrict _) (B.spans v)

lemma Pulls.cost_map {f} (h : A.Pulls B f) (U : Submodule K (d → K)) :
    A.cost (U ⊓ LinearMap.ker f) + B.cost (U.map f) ≤ A.cost U := by
  have hp (v) := ((A.test v).pulls_restrict U).trans (h v)
  have hc := cost_flag (A := A) (B := B) hp
  rwa [LinearMap.ker_comp, Submodule.map_comap_eq, LinearMap.range_comp,
    Submodule.range_subtype] at hc

lemma Pulls.cost_id {T : TestSystem S d} (h : A.Pulls T LinearMap.id) (U) :
    T.cost U ≤ A.cost U := by
  simpa [cost_bot] using h.cost_map U

lemma Pulls.cost_eq {T : TestSystem S d} (h : A.Pulls T LinearMap.id)
    (k : T.Pulls A LinearMap.id) :
    A.cost = T.cost :=
  funext fun U => le_antisymm (k.cost_id U) (h.cost_id U)

lemma exists_quotient [Finite e] (h : A.DefinedOver E)
    {f : (d → K) →ₗ[K] (e → K)} (hf : Surjective f) :
    ∃ B : TestSystem S e, B.DefinedOver E ∧ A.Pulls B f ∧
      A.cost (LinearMap.ker f) + B.cost ⊤ = A.cost ⊤ := by
  choose T ht he hp hc using fun v => Tests.exists_quotient (A.spans v) (h v) hf
  refine ⟨⟨T,ht⟩, he, hp, ?_⟩
  rw [cost_top, cost_top]
  unfold cost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_add, ← hc]

end

/-! ## Greedy square replacement -/

lemma exists_basis [Fintype d] (A : TestSystem S d) :
    ∃ B : BasisSystem S d, A.Pulls B.toTest LinearMap.id ∧ B.toTest.Pulls A LinearMap.id ∧
      (∀ E, A.DefinedOver E → B.toTest.DefinedOver E) := by
  choose r hr using fun v => (A.spans v).exists_optimal' (finrank_fintype_fun_eq_card K).symm
  let T := fun v => (A.test v).sub (r v)
  let B : BasisSystem S d := {
    matrix v := (T v).matrix
    wt v := (T v).wt
    li v := (T v).matrix_li_iff.mpr (hr v).isBasis.2 }
  have ht (v) : B.toTest.test v = T v := (T v).ofMatrix_matrix
  exact ⟨B,
    fun v => by rw [ht]; exact (A.test v).pulls_sub (r v),
    fun v => by rw [ht]; exact (hr v).pulls,
    fun _ h v => by rw [ht]; exact (h v).sub (r v)⟩

end TestSystem

/-! ## Square systems -/

namespace BasisSystem
variable [Fintype d] (B : BasisSystem S d) {E : LocalCoeff S}

lemma cost :
    B.toTest.cost ⊤ = ∑ v, v.val.weight * ∑ i, B.wt v i := by
  rw [B.toTest.cost_top]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact congrArg (_ * ·) (Tests.ofMatrix_cost K (B.li v) _)

lemma definedOver_iff :
    B.toTest.DefinedOver E ↔ ∀ v i j, B.matrix v i j ∈ E v :=
  forall_congr' fun _ => Tests.ofMatrix_definedOver _ _

variable {B}

lemma compound_definedOver (h : B.toTest.DefinedOver E) (k : ℕ) :
    (B.compound k).toTest.DefinedOver E := by
  rw [definedOver_iff] at h ⊢
  intro v I J
  rw [matrix_compound, Matrix.compound_apply, Matrix.det_apply']
  exact (E v).sum_mem fun _ _ => (E v).mul_mem (intCast_mem _ _)
    ((E v).prod_mem (fun _ _ => h v _ _))

end BasisSystem

variable [Fintype d]

open Finset in
lemma sum_sum_powersetCard (k : ℕ) (f : d → ℝ) :
    (∑ I : Set.powersetCard d k, ∑ i ∈ I.val, f i) =
      incidenceCard (Fintype.card d) k * ∑ i, f i := by
  classical
  calc
    _ = ∑ I ∈ powersetCard k univ, ∑ i ∈ I, f i := by
      symm
      apply sum_subtype
      intro I
      simp
    _ = ∑ i, ∑ _I ∈ (powersetCard k univ).filter (i ∈ ·), f i :=
      sum_comm' (fun I i => by simp)
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hc := card_filter_add_card_filter_not (s := powersetCard k univ) (i ∈ ·)
      have he : (powersetCard k univ).filter (fun I => ¬i ∈ I) =
          powersetCard k (univ.erase i) := by ext; simp [subset_erase,and_comm]
      rw [he, card_powersetCard, card_powersetCard, card_erase_of_mem (mem_univ i),
        card_univ] at hc
      rw [sum_const, nsmul_eq_mul, incidenceCard, ← hc, Nat.add_sub_cancel]

lemma BasisSystem.cost_compound (B : BasisSystem S d) (k : ℕ) :
    (B.compound k).toTest.cost ⊤ =
      incidenceCard (Fintype.card d) k * B.toTest.cost ⊤ := by
  rw [cost, cost, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp_rw [wt_compound]
  rw [sum_sum_powersetCard, mul_left_comm]

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_IntegerHeight
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qFinPlace_resPrime _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The ordinary projective height

Dictionary between Sharp, Mathlib height, and normalized-place API.
Also precise estimates for integer vectors.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Filter Real

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable {d : Type} (v : Place K)

lemma supNormAt_nonneg (x : d → K) : 0 ≤ supNormAt v x := v.abvMax_nonneg x

lemma supNormAt_smul (a : K) (x : d → K) :
    supNormAt v (a • x) = v.abv a * supNormAt v x := by
  unfold supNormAt
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  rw [Real.mul_iSup_of_nonneg (v.abv.nonneg a)]

lemma supNormAt_map (i : K →+* F) (w : Place F) (x : d → K) :
    supNormAt w (fun j => i (x j)) = supNormAt (w.comap i) x := by simp [supNormAt]

section Finite
variable [Finite d]

lemma supNormAt_pos {x : d → K} (hx : x ≠ 0) : 0 < supNormAt v x :=
  v.abvMax_pos (Set.finite_range x) hx

lemma le_supNormAt (x : d → K) (j : d) : v.abv (x j) ≤ supNormAt v x :=
  v.le_abvMax (Set.finite_range x) j

lemma hasFiniteSupport_log_supNormAt (x : d → K) :
    Function.HasFiniteSupport (fun v : Place K => log (supNormAt v x)) :=
  Place.hasFiniteSupport_log_abvMax (Set.finite_range x)

lemma projHt_eq_height (x : d → K) :
    projHt x = Height.logHeight x / Module.finrank ℚ K :=
  (Place.logHeight_eq x (Set.finite_range x)).symm

lemma projHt_nonneg (x : d → K) : 0 ≤ projHt x := by
  rw [projHt_eq_height]
  exact div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)

lemma projHt_smul {a : K} (ha : a ≠ 0) (x : d → K) : projHt (a • x) = projHt x := by
  rw [projHt_eq_height, projHt_eq_height, Height.logHeight_smul_eq_logHeight x ha]

lemma projHt_map (i : K →+* F) (x : d → K) : projHt (fun j => i (x j)) = projHt x := by
  rw [projHt_eq_height, projHt_eq_height]
  exact Place.normalized_logHeight_comp i (Set.finite_range x)

end Finite

/-! ## Primitive representatives -/

lemma castVec_ne_zero {x : d → ℤ} (hx : x ≠ 0) : (fun i => (x i : ℚ)) ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  exact Function.ne_iff.mpr ⟨j, Int.cast_ne_zero.mpr hj⟩

open Finset
variable [Fintype d]

lemma exists_primitive_repr {x : d → ℚ} (hx : x ≠ 0) :
    ∃ (a : ℚ) (y : d → ℤ), x = a • (fun i => (y i : ℚ)) ∧ univ.gcd y = 1 := by
  have : Nonempty d := (Function.ne_iff.mp hx).nonempty
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose m hm using hb
  obtain ⟨y, hy, hy'⟩ := Finset.extract_gcd m univ_nonempty
  refine ⟨(univ.gcd m : ℤ) / (b.val : ℚ), y, ?_, hy'⟩
  funext i
  have hne : (b.val : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero b.property)
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hne, mul_comm]
  specialize hm i
  rw [hy i (mem_univ _)] at hm
  simpa [zsmul_eq_mul] using hm.symm

lemma supNormAt_inf_intCast (w : NumberField.InfinitePlace K) (x : d → ℤ) :
    supNormAt (.inf w) (fun i => (x i : K)) = ‖x‖ := by
  have e (i) : (Place.inf w).abv (x i) = ‖x i‖ := w.map_intCast _
  apply le_antisymm
  · exact Real.iSup_le (fun i => (e i).le.trans (norm_le_pi_norm x i)) (norm_nonneg _)
  · rw [pi_norm_le_iff_of_nonneg (supNormAt_nonneg _ _)]
    exact fun i => (e i).ge.trans (le_supNormAt _ (fun i => (x i : K)) i)

omit [Fintype d] in
lemma supNormAt_intCast_le_one (hv : ¬v.IsInf) (x : d → ℤ) :
    supNormAt v (fun i => (x i : K)) ≤ 1 :=
  Real.iSup_le
    (fun _ => (v.isNonarchimedean hv).apply_intCast_le_one)
    zero_le_one

lemma supNormAt_finite_gcd (v : FinPlace ℚ) {x : d → ℤ} (hg : univ.gcd x = 1) :
    supNormAt (.fin v) (fun i => (x i : ℚ)) = 1 := by
  have : Nonempty d := (Finset.gcd_ne_zero_iff.mp (hg ▸ one_ne_zero)).nonempty
  have he := Place.abvMax_fin_pow v (Set.finite_range (fun i => (x i : ℚ)))
  have : v.deg = 1 := (Place.fin v).rat_deg
  rw [this, pow_one, Rat.iSup_finitePlace_apply_eq_one_of_gcd_eq_one _ hg] at he
  exact he

lemma projHt_gcd {x : d → ℤ} (hg : univ.gcd x = 1) :
    projHt (fun i => (x i : ℚ)) = log ‖x‖ := by
  simp only [projHt, Place.rat_weight, one_mul]
  rw [Place.finsum_split (hasFiniteSupport_log_supNormAt _)]
  simp [supNormAt_inf_intCast, supNormAt_finite_gcd _ hg]

lemma Marks.finsum_le_sum (S : Marks K) {f : Place K → ℝ}
    (hf : Function.HasFiniteSupport f) (hout : ∀ v ∉ S, f v ≤ 0) :
    ∑ᶠ v, f v ≤ ∑ v : S, f v.val := by
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond]
  refine le_trans ?_ (finsum_mem_def {v | v ∈ S} f).ge
  refine finsum_le_finsum' hf (S.finite_set.subset (Set.support_indicator_subset ..)) ?_
  intro v
  by_cases hv : v ∈ {v | v ∈ S}
  · rw [Set.indicator_of_mem hv]
  · rw [Set.indicator_of_notMem hv]
    exact hout v hv

lemma exp_projHt_le_prod (S : Marks ℚ) {x : d → ℤ} (hx : x ≠ 0) :
    exp (projHt (fun i => (x i : ℚ))) ≤
      ∏ v : S, supNormAt v.val (fun i => (x i : ℚ)) := by
  simp only [projHt, Place.rat_weight, one_mul]
  refine le_trans (exp_le_exp.mpr (S.finsum_le_sum (hasFiniteSupport_log_supNormAt _) ?_)) ?_
  · intro v hv
    exact log_nonpos (supNormAt_nonneg _ _)
      (supNormAt_intCast_le_one v (fun h => hv (S.mem_of_isInf h)) _)
  · rw [exp_sum]
    exact (prod_congr rfl (fun _ _ => exp_log (supNormAt_pos _ (castVec_ne_zero hx)))).le

lemma prod_supNormAt_le_norm (S : Marks ℚ) (x : d → ℤ) :
    (∏ v : S, supNormAt v.val (fun i => (x i : ℚ))) ≤ ‖x‖ := by
  rw [S.prod, Fintype.prod_unique, Marks.inf_val, supNormAt_inf_intCast]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => supNormAt_nonneg _ _) (fun p _ =>
      supNormAt_intCast_le_one _ (Place.not_isInf_fin p.val) _))

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Mag
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Weighted magnitudes

Local magnitude estimates, notably functoriality up to a
factor constant in time for filtered maps.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [NormedField L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

open Real

variable (A : Tests K L V) (t : ℝ)

private lemma finite_mag (x : V) :
    Set.Finite (insert 0 (Set.range fun j => exp (A.wt j * t) * ‖A.row j x‖)) :=
  (Set.finite_range _).insert _

lemma mag_nonneg (x : V) : 0 ≤ A.mag t x :=
  le_csSup (A.finite_mag t x).bddAbove (Set.mem_insert _ _)

lemma le_mag (j : A.ι) (x : V) :
    exp (A.wt j * t) * ‖A.row j x‖ ≤ A.mag t x :=
  le_csSup (A.finite_mag t x).bddAbove (Set.mem_insert_of_mem _ (Set.mem_range_self j))

lemma norm_le (j : A.ι) (x : V) :
    ‖A.row j x‖ ≤ exp (-(A.wt j * t)) * A.mag t x := by
  rw [exp_neg, le_inv_mul_iff₀ (exp_pos _)]
  exact A.le_mag _ _ _

variable {A t}

lemma mag_le {x : V} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j, exp (A.wt j * t) * ‖A.row j x‖ ≤ b) : A.mag t x ≤ b := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro _ (rfl|⟨j,rfl⟩)
  · exact hb
  · exact h j


lemma mag_le_iff {x : V} {b : ℝ} (hb : 0 ≤ b) :
    A.mag t x ≤ b ↔ ∀ j, exp (A.wt j * t) * ‖A.row j x‖ ≤ b :=
  ⟨fun h j => (A.le_mag t j x).trans h, mag_le hb⟩

lemma mag_le_exp {x : V} {u : ℝ} :
    A.mag t x ≤ exp u ↔ ∀ j, ‖A.row j x‖ ≤ exp (u - A.wt j * t) := by
  simp only [mag_le_iff (exp_pos u).le, exp_sub, le_div_iff₀' (exp_pos _)]

lemma mag_le_rpow {x : V} {H s : ℝ} (hH : 0 < H) :
    A.mag (log H) x ≤ H ^ s ↔ ∀ j, ‖A.row j x‖ ≤ H ^ (s - A.wt j) := by
  simp only [rpow_def_of_pos hH, mag_le_exp, sub_mul, mul_comm (log H)]

variable (A t)

lemma mag_iSup (x : V) :
    A.mag t x = ⨆ j, exp (A.wt j * t) * ‖A.row j x‖ := by
  apply le_antisymm
  · exact mag_le (Real.iSup_nonneg (fun _ => by positivity)) (le_ciSup ((Set.finite_range _).bddAbove))
  · exact Real.iSup_le (fun j => A.le_mag _ j _) (mag_nonneg ..)

lemma mag_smul (c : K) (x : V) :
    A.mag t (c • x) = ‖algebraMap K L c‖ * A.mag t x := by
  rw [mag_iSup, mag_iSup, Real.mul_iSup_of_nonneg (norm_nonneg _)]
  simp_rw [map_smul, Algebra.smul_def, norm_mul, mul_left_comm ‖_‖]

lemma mag_add_le (x y : V) : A.mag t (x+y) ≤ A.mag t x + A.mag t y := by
  refine mag_le (add_nonneg (mag_nonneg ..) (mag_nonneg ..)) fun j => ?_
  rw [map_add]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (exp_pos _).le).trans ?_
  rw [mul_add]
  exact add_le_add (A.le_mag ..) (A.le_mag ..)

lemma mag_nonarch (h : IsNonarchimedean (norm : L → ℝ)) :
    IsNonarchimedean (A.mag t) := by
  intro x y
  refine mag_le ((mag_nonneg ..).trans (le_max_left ..)) fun j => ?_
  rw [map_add]
  refine (mul_le_mul_of_nonneg_left (h ..) (exp_pos _).le).trans ?_
  rw [mul_max_of_nonneg _ _ (exp_pos _).le]
  exact max_le_max (A.le_mag ..) (A.le_mag ..)

lemma mag_append (B : Tests K L V) (x : V) :
    (A.append B).mag t x = max (A.mag t x) (B.mag t x) := by
  apply le_antisymm
  · refine mag_le ((mag_nonneg ..).trans (le_max_left ..)) ?_
    rintro (i|i)
    · exact (A.le_mag t i x).trans (le_max_left ..)
    · exact (B.le_mag t i x).trans (le_max_right ..)
  · exact max_le
      (mag_le (mag_nonneg ..) fun i => (A.append B).le_mag t (Sum.inl i) x)
      (mag_le (mag_nonneg ..) fun i => (A.append B).le_mag t (Sum.inr i) x)

lemma mag_coords (L : Type) [NormedField L] [Algebra K L] [Finite d] (x : d → K) :
    (coords K L d).mag t x = ⨆ i, ‖algebraMap K L (x i)‖ := by
  rw [mag_iSup]
  change (⨆ i, exp (0 * t) * ‖algebraMap K L (x i)‖) = _
  simp

/-! ## Comparison -/

/-- Time change. -/
lemma mag_change (t' c : ℝ) (h : ∀ j, A.wt j * (t - t') ≤ c) (x : V) :
    A.mag t x ≤ exp c * A.mag t' x := by
  refine mag_le (mul_nonneg (exp_pos _).le (mag_nonneg ..)) fun j => ?_
  have hj := h j
  rw [mul_sub, sub_le_iff_le_add] at hj
  refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hj) (norm_nonneg _)).trans ?_
  rw [exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.le_mag ..) (exp_pos _).le

lemma mag_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : ℝ) (x : V),
    A.mag u x ≤ exp (C * |u - v|) * A.mag v x := by
  obtain ⟨C,hC⟩ := (Set.finite_range fun j => |A.wt j|).bddAbove
  refine ⟨max C 0, le_max_right .., fun u v => A.mag_change _ _ _ fun j => ?_⟩
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((hC ⟨j,rfl⟩).trans (le_max_left ..)) (abs_nonneg _)

variable {A}

/-- Weighted bound for arbitrary linear forms in the flag. -/
lemma bound_flag {s : ℝ} {ℓ} (h : ℓ ∈ A.flag s) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x, exp (s * t) * ‖ℓ x‖ ≤ C * A.mag t x := by
  induction h using Submodule.span_induction with
  | mem ℓ hm =>
    obtain ⟨j,hj,rfl⟩ := hm
    refine ⟨1, fun t ht x => ?_⟩
    rw [one_mul]
    exact le_trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj ht)) (norm_nonneg _)) (A.le_mag ..)
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ ih ik =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := ik
    refine ⟨C+D, fun t ht x => ?_⟩
    rw [LinearMap.add_apply, add_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (exp_pos _).le).trans ?_
    rw [mul_add]
    exact add_le_add (hC _ ht _) (hD _ ht _)
  | smul a _ _ ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨‖a‖ * C, fun t ht x => ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, norm_mul, mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC _ ht _) (norm_nonneg _)

private lemma le_exp (x : ℝ) : x ≤ exp x := by linarith [Real.add_one_le_exp x]

/-- Filtered maps are bounded uniformly in positive time. -/
lemma Pulls.mag_bound {B : Tests K L W} {f : V →ₗ[K] W} (h : A.Pulls B f) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x, B.mag t (f x) ≤ exp C * A.mag t x := by
  choose c hc using fun j => bound_flag (h j)
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, fun t ht x => mag_le (mul_nonneg (exp_pos _).le (mag_nonneg ..))
    fun j => (hc j t ht x).trans (mul_le_mul_of_nonneg_right
      ((hC ⟨j,rfl⟩).trans (le_exp C)) (mag_nonneg ..))⟩

variable {t}

lemma Spans.bound (h : A.Spans) (t : ℝ) (ℓ : V →ₗ[K] L) :
    ∃ C : ℝ, ∀ x, ‖ℓ x‖ ≤ exp C * A.mag t x := by
  obtain ⟨s,hs⟩ := (Set.finite_range A.wt).bddBelow
  have hm : ℓ ∈ A.flag s := by rw [h.flag_eq_top (fun i => hs ⟨i,rfl⟩)]; trivial
  obtain ⟨C,hC⟩ := bound_flag hm
  specialize hC 0 le_rfl
  simp only [mul_zero, exp_zero, one_mul] at hC
  obtain ⟨D,_,hD⟩ := A.mag_lip
  refine ⟨C + D * |0 - t|, fun x => (hC x).trans ?_⟩
  rw [exp_add, mul_assoc]
  exact mul_le_mul (le_exp C) (hD ..) (mag_nonneg ..) (exp_pos _).le

lemma Spans.mag_pos (h : A.Spans) (t : ℝ) {x : V} (hx : x ≠ 0) : 0 < A.mag t x := by
  refine lt_of_le_of_ne (mag_nonneg ..) fun he => hx ?_
  let b := Free.chooseBasis K V
  apply b.repr.injective
  rw [map_zero]
  ext i
  obtain ⟨C,hC⟩ := h.bound t ((Algebra.linearMap K L).comp (b.coord i))
  specialize hC x
  rw [← he, mul_zero, norm_le_zero_iff] at hC
  exact (map_eq_zero (algebraMap K L)).mp hC

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Height
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Heights for systems of tests

Line costs as heights for adelic gauges; comparisons and functoriality.
Includes naturality of the stable hull.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

open Gauge

namespace Marks
variable (S)

lemma fill_zero (f : S → ℝ) {v : Place K} (hv : v ∉ S) : S.fill f v = 0 :=
  dite_eq_right hv

lemma eventually_out : ∀ᶠ v : Place K in cofinite, v ∉ S := by
  simpa [Filter.eventually_cofinite] using S.finite_set

lemma light_fill (f : S → ℝ) : Light (S.fill f) :=
  light_iff_eventually.mpr (S.eventually_out.mono (fun _ => S.fill_zero f))

lemma mean_eq_sum {f : Place K → ℝ} (h : ∀ v ∉ S, f v = 0) :
    mean f = ∑ v : S, v.val.weight * f v.val := by
  have hl : Light f := light_iff_eventually.mpr (S.eventually_out.mono h)
  rw [← hl.hasSum.tsum_eq, ← tsum_subtype_eq_of_support_subset (s := {v | v ∈ S})]
  · change (∑' v : S, v.val.weight * f v.val) = _
    rw [tsum_fintype]
  · intro v hv
    by_contra hvs
    exact hv (by dsimp; rw [h v hvs, mul_zero])

lemma mean_fill (f : S → ℝ) :
    mean (S.fill f) = ∑ v : S, v.val.weight * f v := by
  rw [S.mean_eq_sum (fun _ => S.fill_zero f)]
  simp_rw [S.fill_val]

lemma mass_nonneg : 0 ≤ S.mass :=
  Finset.sum_nonneg (fun v _ => v.val.weight_pos.le)

lemma mean_fill_const (c : ℝ) :
    mean (S.fill (fun _ => c)) = S.mass * c := by
  rw [mean_fill, mass, Finset.sum_mul]

end Marks

lemma good_supNormAt [Finite d] : Good (supNormAt (K := K) (d := d)) := good_sup

lemma hasMean_projHt [Finite d] (x : d → K) :
    HasMean (fun v => log (supNormAt v x)) (projHt x) :=
  good_supNormAt.hasMean_height x

lemma Tests.Spans.isGauge {V : Type} [AddCommGroup V] [Module K V] {v : Place K}
    {A : Tests K v.Completion V} (h : A.Spans) (t : ℝ) :
    IsGauge v (A.mag t) where
  nonneg := A.mag_nonneg t
  add_le := A.mag_add_le t
  smul a x := by rw [Tests.mag_smul, Place.norm_algebraMap, abv_place]
  nonarch hv := A.mag_nonarch t ((isSeminorm_completion v).nonarch hv)
  bound f := by
    obtain ⟨C,hC⟩ := h.bound t ((Algebra.linearMap K v.Completion).comp f)
    refine ⟨exp C, fun x => ?_⟩
    rw [abv_place, ← Place.norm_algebraMap]
    exact hC x

namespace TestSystem

variable (A : TestSystem S d) (t : ℝ)

lemma mag_marked (v : S) : A.mag t v.val = (A.test v).mag t := by
  ext
  rw [mag, dite_eq_left v.property]

lemma mag_unmarked {v : Place K} (hv : v ∉ S) : A.mag t v = supNormAt v := by
  ext
  rw [mag, dite_eq_right hv]

lemma mag_eq_test {v : Place K} (hv : v ∈ S) :
    A.mag t v = (A.test ⟨v,hv⟩).mag t :=
  A.mag_marked t ⟨v,hv⟩

variable [Finite d]

lemma good : Good (A.mag t) :=
  good_of_eventuallyEq (fun v => by
    by_cases hv : v ∈ S
    · rw [A.mag_eq_test t hv]
      exact (A.spans ⟨v,hv⟩).isGauge t
    · rw [A.mag_unmarked t hv]
      exact isGauge_sup v) good_supNormAt
    (S.eventually_out.mono fun _ hv => A.mag_unmarked t hv)

lemma mag_nonneg (v) (x) : 0 ≤ A.mag t v x := (A.good t).nonneg ..
lemma mag_pos (v) {x} (hx : x ≠ 0) : 0 < A.mag t v x := (A.good t).pos v hx

lemma mag_zero (v) : A.mag t v 0 = 0 := (A.good t).map_zero _

lemma hasMean_ht (x) : HasMean (fun v => log (A.mag t v x)) (A.ht t x) :=
  (A.good t).hasMean_height x

lemma ht_zero : A.ht t 0 = 0 := (A.good t).height_zero

lemma ht_sub_projHt (x) :
    A.ht t x - projHt x =
      ∑ v : S, v.val.weight *
        (log ((A.test v).mag t x) - log (supNormAt v.val x)) := by
  rw [← ((A.hasMean_ht t x).sub (hasMean_projHt x)).eq, S.mean_eq_sum]
  · simp_rw [mag_marked]
  · intro v hv
    rw [A.mag_unmarked t hv, sub_self]

lemma ht_sub_ht (B : TestSystem S d) (u : ℝ) (x) :
    A.ht t x - B.ht u x =
      ∑ v : S, v.val.weight *
        (log ((A.test v).mag t x) - log ((B.test v).mag u x)) := by
  rw [← ((A.hasMean_ht t x).sub (B.hasMean_ht u x)).eq, S.mean_eq_sum]
  · simp_rw [mag_marked]
  · intro v hv
    rw [A.mag_unmarked t hv, B.mag_unmarked u hv, sub_self]

lemma ht_le_of_marked {A B : TestSystem S d} {t u : ℝ} {x} (hx : x ≠ 0)
    {C : S → ℝ} (h : ∀ v, (A.test v).mag t x ≤ exp (C v) * (B.test v).mag u x) :
    A.ht t x ≤ B.ht u x + ∑ v : S, v.val.weight * C v := by
  rw [← sub_le_iff_le_add', ht_sub_ht]
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ v.val.weight_pos.le
  rw [sub_le_iff_le_add, ← log_exp (C v),
    ← log_mul (exp_ne_zero _) ((B.spans v).mag_pos u hx).ne']
  exact log_le_log ((A.spans v).mag_pos t hx) (h v)

/-- Uniform Lipschitz estimate in time. -/
lemma ht_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t u : ℝ) (x),
    A.ht t x ≤ A.ht u x + C * |t - u| := by
  choose c hc h using fun v => (A.test v).mag_lip
  let C := ∑ v : S, v.val.weight * c v
  have hC : 0 ≤ C := Finset.sum_nonneg (fun v _ => mul_nonneg v.val.weight_pos.le (hc v))
  refine ⟨C,hC,fun t u x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, ht_zero, ht_zero, zero_add]
    exact mul_nonneg hC (abs_nonneg _)
  unfold C
  rw [Finset.sum_mul]
  simp_rw [mul_assoc]
  exact ht_le_of_marked hx fun v => h v t u x

lemma ht_compare (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |A.ht t x - projHt x| ≤ C := by
  obtain ⟨E,hE,he⟩ := (A.good t).bound_map good_supNormAt LinearMap.id
  obtain ⟨F,hF,hf⟩ := good_supNormAt.bound_map (A.good t) LinearMap.id
  refine ⟨max (max (mean E) (mean F)) 0, le_max_right .., fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, ht_zero, projHt_zero, sub_self, abs_zero]
    exact le_max_right ..
  apply le_sup_of_le_left
  rw [abs_sub_le_iff]
  constructor
  · exact le_trans (sub_le_iff_le_add'.mpr
      ((A.good t).height_le_add good_supNormAt hF hx (fun v => hf v x))) (le_max_right ..)
  · exact le_trans (sub_le_iff_le_add'.mpr
      (good_supNormAt.height_le_add (A.good t) hE hx (fun v => he v x))) (le_max_left ..)

/-- Comparison to ordinary height; uniform linear-in-time loss. -/
lemma ht_compare_linear :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ x, |A.ht t x - projHt x| ≤ C * t := by
  obtain ⟨C,hC,h⟩ := A.ht_lip
  obtain ⟨D,hD,g⟩ := A.ht_compare 0
  refine ⟨C + D, add_nonneg hC hD, fun t ht x => ?_⟩
  rw [add_mul]
  refine (abs_sub_le _ (A.ht 0 x) _).trans
    (add_le_add ?_ ((g x).trans (le_mul_of_one_le_right hD ht)))
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  have ht' : |t| = t := abs_of_nonneg (zero_le_one.trans ht)
  constructor
  · simpa only [sub_zero, ht'] using h t 0 x
  · simpa only [zero_sub, abs_neg, ht'] using h 0 t x

/-! ## Functoriality -/

variable [Finite e]

/-- Local uniform comparisons at marked places imply global
uniform comparison on points related by a fixed linear map.
Works also with comparisons on subspaces only (e.g. partial inverse). -/
lemma ht_map_le (B : TestSystem S e) (f : (d → K) →ₗ[K] (e → K))
    (p : ℝ → (d → K) → Prop)
    (h : ∀ v, ∃ C : ℝ, ∀ t x, p t x →
      (B.test v).mag t (f x) ≤ exp C * (A.test v).mag t x) :
    ∃ C : ℝ, ∀ t x, p t x → f x ≠ 0 → B.ht t (f x) ≤ A.ht t x + C := by
  obtain ⟨E,hE,he⟩ := good_supNormAt.bound_map good_supNormAt f
  choose c hc using h
  let F (v : Place K) := if hv : v ∈ S then c ⟨v,hv⟩ else E v
  have hF : Light F := by
    rw [light_iff_eventually]
    filter_upwards [hE.eventually, S.eventually_out] with v he hv
    simp [F, hv, he]
  refine ⟨mean F, fun t x hp hx => (B.good t).height_le_add (A.good t) hF hx fun v => ?_⟩
  unfold F
  split_ifs with hv
  · rw [A.mag_eq_test t hv, B.mag_eq_test t hv]
    exact hc _ _ _ hp
  · rw [A.mag_unmarked t hv, B.mag_unmarked t hv]
    exact he v x

variable {A} {B : TestSystem S e} {f : (d → K) →ₗ[K] (e → K)}

lemma Pulls.ht_le (h : A.Pulls B f) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x, f x ≠ 0 → B.ht t (f x) ≤ A.ht t x + C := by
  obtain ⟨C,hC⟩ := A.ht_map_le B f (fun t _ => 0 ≤ t) (fun v =>
    ((h v).mag_bound).imp fun _ hc t x ht => hc t ht x)
  exact ⟨C, fun t ht x => hC t x ht⟩

section
omit [Finite d] [Finite e]
variable {t}

lemma mem_low {x} {r} (h : A.ht t x ≤ r) : x ∈ A.low t r :=
  Submodule.subset_span h

lemma low_le {W : Submodule K (d → K)} {r} (h : ∀ x, x ≠ 0 → A.ht t x ≤ r → x ∈ W) :
    A.low t r ≤ W := by
  rw [low, Submodule.span_le]
  intro x hx
  by_cases hx' : x = 0
  · rw [hx']
    exact W.zero_mem
  · exact h x hx' hx

lemma low_map_le {W : Submodule K (e → K)} {r}
    (h : ∀ x, f x ≠ 0 → A.ht t x ≤ r → f x ∈ W) :
    (A.low t r).map f ≤ W := by
  refine Submodule.map_le_iff_le_comap.mpr (low_le fun x _ hx => ?_)
  change f x ∈ W
  by_cases hfx : f x = 0
  · rw [hfx]
    exact W.zero_mem
  · exact h x hfx hx

lemma low_mono (A : TestSystem S d) (t) : Monotone (A.low t) :=
  fun _ _ h => low_le fun _ _ hx => mem_low (hx.trans h)

end

end TestSystem

lemma eventually_add_lt_slope {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ t in atTop, a * t + C < b * t := by
  filter_upwards [eventually_gt_atTop (C / (b - a))] with t ht
  rw [div_lt_iff₀' (sub_pos.mpr h), sub_mul, lt_sub_iff_add_lt'] at ht
  exact ht

namespace TestSystem

variable {A : TestSystem S d} {B : TestSystem S e} {f : (d → K) →ₗ[K] (e → K)}
  {U : Submodule K (d → K)} {V : Submodule K (e → K)} {s : ℝ}

/-- On the right of s, agreement in a small interval. -/
lemma StableHull.agrees (h : A.StableHull s U) :
    ∃ b > s, ∀ a ∈ Set.Ioc s b, ∀ᶠ t in atTop, A.low t (a * t) = U := by
  obtain ⟨δ,hδ,hup⟩ := h.upper
  refine ⟨s + δ, lt_add_of_pos_right _ hδ, fun a ha => ?_⟩
  filter_upwards [hup, h.lower a ha.1, eventually_ge_atTop (0:ℝ)] with t hup hlow ht
  exact le_antisymm ((A.low_mono t (mul_le_mul_of_nonneg_right ha.2 ht)).trans hup) hlow

lemma stableHull_of_agrees {b} (hb : s < b)
    (h : ∀ a ∈ Set.Ioc s b, ∀ᶠ t in atTop, A.low t (a * t) = U) :
    A.StableHull s U where
  upper := by
    refine ⟨b - s, sub_pos.mpr hb, ?_⟩
    rw [add_sub_cancel]
    exact (h b ⟨hb,le_rfl⟩).mono fun _ he => he.le
  lower a ha := by
    filter_upwards [h (min a b) ⟨lt_min ha hb,min_le_right ..⟩,
      eventually_ge_atTop (0:ℝ)] with t he ht
    exact he.ge.trans (A.low_mono t (mul_le_mul_of_nonneg_right (min_le_left ..) ht))

variable [Finite d] [Finite e]

lemma Pulls.eventually_map_low (h : A.Pulls B f) {a b : ℝ} (hab : a < b) :
    ∀ᶠ t in atTop, (A.low t (a * t)).map f ≤ B.low t (b * t) := by
  obtain ⟨C,hC⟩ := h.ht_le
  filter_upwards [eventually_add_lt_slope hab C, eventually_ge_atTop (0:ℝ)] with t he ht
  exact low_map_le fun x hx hlt =>
    mem_low ((hC t ht x hx).trans ((by gcongr : A.ht t x + C ≤ a * t + C).trans he.le))

lemma StableHull.retract (h : B.StableHull s V)
    (f : (d → K) →ₗ[K] (e → K)) (g : (e → K) →ₗ[K] (d → K))
    (hr : g.comp f = LinearMap.id) (hf : A.Pulls B f) (hg : B.Pulls A g) :
    A.StableHull s (V.map g) where
  upper := by
    obtain ⟨δ,hδ,hu⟩ := h.upper
    obtain ⟨ε,hε,hlt⟩ := exists_between hδ
    have ha : s + ε < s + δ := by gcongr
    refine ⟨ε,hε,?_⟩
    filter_upwards [hf.eventually_map_low ha, hu] with t hm hu
    have hle := Submodule.map_mono (f := g) (hm.trans hu)
    rwa [← Submodule.map_comp, hr, Submodule.map_id] at hle
  lower a ha := by
    obtain ⟨b,hsb,hba⟩ := exists_between ha
    filter_upwards [h.lower b hsb, hg.eventually_map_low hba] with t hl hm
    exact (Submodule.map_mono hl).trans hm

end TestSystem

/-- A bit of slack in simultaneous cost and row perturbations. -/
lemma Marks.exists_slack (S : Marks K) {a b : ℝ} (h : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ a + δ + S.mass * δ < b := by
  have hc : 0 < 1 + S.mass := add_pos_of_pos_of_nonneg one_pos S.mass_nonneg
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (div_pos (sub_pos.mpr h) hc)
  rw [lt_div_iff₀' hc, add_mul, one_mul, lt_sub_iff_add_lt', ← add_assoc] at hδ'
  exact ⟨δ,hδ,hδ'⟩

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Minimum
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Successive minima and their sum

For systems of tests as in Global. The sum estimate
is the Arith Minkowski result plus computation of gauge determinant cost,
which is linear in time plus bounded thanks to the greedy algorithm.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

open Gauge

variable [Fintype d] [Fintype e]

private lemma exists_of_center {F G : ℝ → ℝ} {a b c : ℝ}
    (h : ∀ t, 0 ≤ t → F t - (c + G t) ∈ Set.Icc a b) :
    ∃ C : ℝ, ∀ t, 0 ≤ t → |F t - G t| ≤ C := by
  refine ⟨max (-(a+c)) (b+c), fun t ht => ?_⟩
  obtain ⟨h1,h2⟩ := h t ht
  rw [abs_le]
  constructor
  · linarith [le_max_left (-(a+c)) (b+c)]
  · linarith [le_max_right (-(a+c)) (b+c)]

lemma Tests.Spans.logDet_cost [DecidableEq d]
    {v : Place K} {A : Tests K v.Completion (d → K)} (h : A.Spans) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |logDet v (A.mag t) (Pi.basisFun K d) - A.cost * t| ≤ C := by
  obtain ⟨r,hr⟩ := h.exists_optimal' (finrank_fintype_fun_eq_card (η := d) K).symm
  let b := Pi.basisFun K d
  let f := A.row ∘ r
  have hd : (evalMatrix f b).det ≠ 0 := by
    have hli : LinearIndependent v.Completion (A.sub r).matrix.row :=
      (A.sub r).matrix_li_iff.mpr hr.isBasis.2
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_rows_iff_isUnit]
    exact hli
  obtain ⟨c,hc⟩ := hr.pulls.mag_bound
  have main (t) (ht : 0 ≤ t) :=
    (h.isGauge t).logDet_weighted b f hd (fun i => A.wt (r i) * t) c
      (fun x i => A.norm_le t (r i) x)
      (fun x u hu hx => (hc t ht x).trans (mul_le_mul_of_nonneg_left
        (Tests.mag_le hu.le (fun i => by
           rw [← le_inv_mul_iff₀ (exp_pos _), ← exp_neg]
           exact hx i)) (exp_pos _).le))
  simp_rw [← Finset.sum_mul, hr.sum_eq] at main
  exact exists_of_center main


namespace TestSystem

variable (A : TestSystem S d)

/-- The combinatorial cost is the linear coefficient in the gauge
determinant cost. -/
lemma gauge_cost :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |Gauge.cost (A.mag t) - A.cost ⊤ * t| ≤ C := by
  choose c hc using fun v => (A.spans v).logDet_cost
  refine ⟨∑ v, v.val.weight * c v, fun t ht => ?_⟩
  let b := Pi.basisFun K d
  have hu (v : Place K) (hv : v ∉ S) : logDet v (A.mag t v) b = 0 := by
    have hn : ¬ IsArch v := fun h => hv (S.mem_of_isInf h)
    rw [A.mag_unmarked t hv]
    refine le_antisymm (logDet_sup_le_zero v) ?_
    have hl := le_logDet_sup (ι := d) v
    rw [arch_eq_zero hn, mul_zero, neg_zero] at hl
    exact hl
  rw [(A.good t).cost_eq b, S.mean_eq_sum hu, cost_top, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos v.val.weight_pos, mag_marked]
  exact mul_le_mul_of_nonneg_left (hc v t ht) v.val.weight_pos.le

/-- Shared rounding budget for all systems for S. -/
lemma rounds (S : Marks K) (d : Type) [Fintype d] :
    ∃ E, ∀ (A : TestSystem S d) t, Rounds (A.mag t) E := by
  obtain ⟨E,_,_,h⟩ := exists_roundBudget _ S.finite_set
  refine ⟨E, fun A t => h _ (A.mag_nonneg t) ?_⟩
  intro v hv _ x
  rw [A.mag_unmarked t hv]
  exact sup_mem_value v x

/-! ## The minimum functions -/

variable (t : ℝ)

omit [Fintype d] in
lemma low_eq : A.low t = lowSpan K Set.univ (A.ht t) := by
  funext r
  simp [low, lowSpan]

omit [Fintype d] in
lemma minimum_eq : A.minimum t = Arith.minimum K Set.univ (A.ht t) := by
  funext i
  rw [minimum, Arith.minimum, low_eq]

omit [Fintype d] in
lemma minHeight_eq : minHeight (A.mag t) = A.minimum t := (A.minimum_eq t).symm

variable [MinkowskiLaws.{0,0}]

lemma discrete : DiscreteCost K Set.univ (A.ht t) :=
  MinkowskiLaws.discrete (A.good t)

lemma minimum_le_iff {i : ℕ} (hi : i < Fintype.card d) {r : ℝ} :
    A.minimum t i ≤ r ↔ i < finrank K (A.low t r) := by
  rw [minimum_eq, low_eq]
  exact (A.discrete t).minimum_le_iff (by rwa [finrank_fintype_fun_eq_card])

lemma minimum_le {r i} (h : i < finrank K (A.low t r)) : A.minimum t i ≤ r := by
  rw [minimum_eq]
  rw [low_eq] at h
  exact (A.discrete t).minimum_le h

lemma lt_finrank {i : ℕ} (hi : i < Fintype.card d) :
    i < finrank K (A.low t (A.minimum t i)) :=
  (A.minimum_le_iff t hi).mp le_rfl

lemma attained (i) (hi : i < Fintype.card d) :
    IsLeast {r | i < finrank K (A.low t r)} (A.minimum t i) :=
  ⟨A.lt_finrank t hi, fun _ h => A.minimum_le t h⟩
lemma shortest {x} (hx : x ≠ 0) : A.minimum t 0 ≤ A.ht t x := by
  rw [minimum_eq]
  exact (A.discrete t).minimum_zero_le trivial hx

lemma exists_min_vector {i : ℕ} (hi : i < Fintype.card d) :
    ∃ x, x ≠ 0 ∧ A.ht t x = A.minimum t i := by
  rw [minimum_eq]
  obtain ⟨x,_,hx⟩ := (A.discrete t).exists_eq (i := i) (by rwa [finrank_fintype_fun_eq_card])
  exact ⟨x,hx⟩

lemma minimum_mono :
    MonotoneOn (A.minimum t) (Set.Iio (Fintype.card d)) :=
  fun _ _ _ hj hij => A.minimum_le t (hij.trans_lt (A.lt_finrank t hj))

lemma realizes : ∃ b, A.Realizes t b := by
  obtain ⟨b,_,hb⟩ := (A.discrete t).exists_basis (finrank_fintype_fun_eq_card K)
  refine ⟨b, fun i => ?_⟩
  rw [minimum_eq, hb]

lemma minimizing (e : d ≃ Fin (Fintype.card d)) : ∃ b, A.Minimizes t e b := by
  obtain ⟨b,hb⟩ := A.realizes t
  refine ⟨b.reindex e.symm, fun i => ?_⟩
  rw [Basis.reindex_apply, Equiv.symm_symm, hb]

lemma Realizes.low {A : TestSystem S d} {t b} (h : A.Realizes t b) (r) :
    A.low t r = Submodule.span K (b '' {i | A.minimum t i.val ≤ r}) := by
  rw [low_eq, minimum_eq]
  exact (A.discrete t).lowSpan_eq b (fun _ => trivial)
    (fun i => by rw [h, minimum_eq]) r

/-- Representative lemma with constant uniform even in the tests. -/
lemma uniform_representative (S : Marks K) (d : Type) [Fintype d] :
    ∃ C : ℝ, ∀ (A : TestSystem S d) (t : ℝ) (x : d → K),
      ∃ c : K, c ≠ 0 ∧ c • x ∈ ball (A.mag t) (A.ht t x + C) := by
  obtain ⟨E,hE⟩ := rounds S d
  refine ⟨fieldLoss K + mean E, fun A t x => ?_⟩
  rw [← add_assoc]
  exact MinkowskiLaws.represent (A.good t) (hE A t) x

lemma representative : ∃ C : ℝ, ∀ (t : ℝ) (x : d → K), x ≠ 0 →
    ∃ c : K, c ≠ 0 ∧
      (∀ v : Place K, v.IsInf → A.mag t v (c • x) ≤ exp (A.ht t x + C)) ∧
      (∀ v : Place K, ¬ v.IsInf → A.mag t v (c • x) ≤ 1) := by
  obtain ⟨C,hC⟩ := uniform_representative S d
  refine ⟨C, fun t x _ => ?_⟩
  obtain ⟨c,hc,h⟩ := hC A t x
  refine ⟨c,hc, fun v hv => ?_, fun v hv => ?_⟩ <;> simpa [arch, hv] using h v

/-- Sum of minima formula. -/
lemma minsum :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |ordinate (A.minimum t) (Fintype.card d) - A.cost ⊤ * t| ≤ C := by
  obtain ⟨C,hC⟩ := A.gauge_cost
  obtain ⟨E,hE⟩ := rounds S d
  refine ⟨(Fintype.card d : ℝ) * loss (Fintype.card d) E + C, fun t ht =>
    (abs_sub_le _ (Gauge.cost (A.mag t)) _).trans (add_le_add ?_ (hC t ht))⟩
  have h := MinkowskiLaws.sum_minHeight (A.good t) (hE A t)
  rw [finrank_fintype_fun_eq_card, minHeight_eq] at h
  rw [ordinate, abs_of_nonneg h.1]
  exact h.2

/-! ## Comparison, restriction -/

lemma minimum_le_add {A B : TestSystem S d} {t u C}
    (h : ∀ x, x ≠ 0 → A.ht t x ≤ B.ht u x + C)
    {i} (hi : i < Fintype.card d) :
    A.minimum t i ≤ B.minimum u i + C := by
  rw [minimum_eq, minimum_eq]
  exact (A.discrete t).minimum_le_add (B.discrete u) (fun x _ => h x)
    (by rwa [finrank_fintype_fun_eq_card])

lemma minimum_lip : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t u i, i < Fintype.card d → |A.minimum t i - A.minimum u i| ≤ C * |t - u| := by
  obtain ⟨C,hC,h⟩ := A.ht_lip
  refine ⟨C,hC,fun t u i hi => ?_⟩
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨minimum_le_add (fun x _ => h t u x) hi, ?_⟩
  rw [abs_sub_comm]
  exact minimum_le_add (fun x _ => h u t x) hi

lemma minimum_linear : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, 1 ≤ t → ∀ i < Fintype.card d, |A.minimum t i| ≤ C * t := by
  obtain ⟨C,hC,h⟩ := A.minimum_lip
  obtain ⟨D,hD⟩ := (Set.finite_range
    fun i : Fin (Fintype.card d) => |A.minimum 0 i.val|).bddAbove
  refine ⟨C + |D|, add_nonneg hC (abs_nonneg _), fun t ht i hi => ?_⟩
  have hi0 : |A.minimum 0 i| ≤ D := hD ⟨⟨i,hi⟩,rfl⟩
  rw [add_mul]
  specialize h t 0 i hi
  rw [sub_zero, abs_of_nonneg (zero_le_one.trans ht)] at h
  exact (by simpa only [sub_add_cancel] using abs_add_le (A.minimum t i - A.minimum 0 i) (A.minimum 0 i) :
    |A.minimum t i| ≤ |A.minimum t i - A.minimum 0 i| + |A.minimum 0 i|).trans (add_le_add h
    ((hi0.trans (le_abs_self D)).trans (le_mul_of_one_le_right (abs_nonneg _) ht)))

lemma Pulls.minimum_le_add {A : TestSystem S d} {B : TestSystem S e} {f}
    (h : A.Pulls B f) (hf : Function.Injective f) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ i < Fintype.card d,
      B.minimum t i ≤ A.minimum t i + C := by
  obtain ⟨C,hC⟩ := h.ht_le
  refine ⟨C,fun t ht i hi => B.minimum_le t ((A.lt_finrank t hi).trans_le ?_)⟩
  rw [(Submodule.equivMapOfInjective f hf _).finrank_eq]
  refine Submodule.finrank_mono (low_map_le fun x hx hle =>
    mem_low ((hC t ht x hx).trans (add_le_add hle le_rfl)))

variable (U : Submodule K (d → K))

section
omit [MinkowskiLaws.{0,0}]

lemma range_incl : LinearMap.range (incl U) = U := by
  rw [incl, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

lemma cost_restrict : (A.restrict U).cost ⊤ = A.cost U := by
  rw [restrict, cost_comp_top, range_incl]

lemma DefinedOver.restrict {A : TestSystem S d} {E} (h : A.DefinedOver E)
    (U : Submodule K (d → K)) : (A.restrict U).DefinedOver E := h.comp _ _

lemma pulls_incl : (A.restrict U).Pulls A (incl U) := A.pulls_comp _ _

lemma restrict_ht_le :
    ∃ C : ℝ, ∀ t x, x ≠ 0 → (A.restrict U).ht t x ≤ A.ht t (incl U x) + C := by
  obtain ⟨g,hg⟩ := (incl U).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (incl_injective U))
  have hgi (x) : g (incl U x) = x := LinearMap.congr_fun hg x
  obtain ⟨C,hC⟩ := A.ht_map_le (A.restrict U) g
    (fun _ y => incl U (g y) = y) (fun v => ⟨0,fun t y hy => by
      rw [exp_zero, one_mul]
      change (A.test v).mag t (incl U (g y)) ≤ _
      rw [hy]⟩)
  refine ⟨C,fun t x hx => ?_⟩
  specialize hC t (incl U x)
  rw [hgi] at hC
  exact hC rfl hx

lemma low_le_map_restrict :
    ∃ C : ℝ, ∀ t r, A.low t r ≤ U →
      A.low t r ≤ ((A.restrict U).low t (r + C)).map (incl U) := by
  obtain ⟨C,hC⟩ := A.restrict_ht_le U
  refine ⟨C, fun t r h => low_le fun x hx hle => ?_⟩
  have hxU := h (mem_low hle)
  rw [← range_incl U] at hxU
  obtain ⟨y,rfl⟩ := hxU
  have hy : y ≠ 0 := by rintro rfl; exact hx (map_zero _)
  exact ⟨y, mem_low ((hC t y hy).trans (add_le_add hle le_rfl)), rfl⟩

end

/-- Low subspace full iff thresholds passed. -/
lemma low_top {r} (h : ∀ i < Fintype.card d, A.minimum t i ≤ r) :
    A.low t r = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
  rw [finrank_fintype_fun_eq_card]
  by_contra! hc
  exact lt_irrefl _ ((A.minimum_le_iff t hc).mp (h _ hc))

lemma minimum_le_restrict :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ i < finrank K U,
      A.minimum t i ≤ (A.restrict U).minimum t i + C := by
  simpa only [Fintype.card_fin] using (A.pulls_incl U).minimum_le_add (incl_injective U)

lemma restrict_minimum_le :
    ∃ C : ℝ, ∀ t i, i < Fintype.card d → A.low t (A.minimum t i) ≤ U →
      (A.restrict U).minimum t i ≤ A.minimum t i + C := by
  obtain ⟨C,hC⟩ := A.low_le_map_restrict U
  refine ⟨C,fun t i hi h => (A.restrict U).minimum_le t ?_⟩
  exact (A.lt_finrank t hi).trans_le ((Submodule.finrank_mono (hC _ _ h)).trans
    (Submodule.finrank_map_le ..))

end TestSystem
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Polygon
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Convergence, polygons and subspaces

We study possible limits of normalized minima (profiles) and their
relation to subspace costs. In particular:

* Profile ordinates give lower bounds on costs.
* Stable hulls determine profile dimensions at cuts; existence
  of stable hulls at all cuts is equivalent to convergence.
* Convergence gives polygon and face space conclusions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

/-! ## Passing estimates to slopes -/

section
variable {X : Type*} {l : Filter X} {t : X → ℝ} {f g : X → ℝ} {a b : ℝ}

lemma slope_lt_eventually (ht : Tendsto t l atTop)
    (hf : Tendsto (fun x => f x / t x) l (𝓝 a)) (h : a < b) :
    ∀ᶠ x in l, f x < b * t x := by
  filter_upwards [hf.eventually (gt_mem_nhds h), ht.eventually (eventually_gt_atTop 0)]
    with x h hx
  exact (div_lt_iff₀ hx).mp h

lemma lt_slope_eventually (ht : Tendsto t l atTop)
    (hf : Tendsto (fun x => f x / t x) l (𝓝 a)) (h : b < a) :
    ∀ᶠ x in l, b * t x < f x := by
  filter_upwards [hf.eventually (lt_mem_nhds h), ht.eventually (eventually_gt_atTop 0)]
    with x h hx
  exact (lt_div_iff₀ hx).mp h


lemma slope_le [l.NeBot] (ht : Tendsto t l atTop)
    (hf : Tendsto (fun x => f x / t x) l (𝓝 a))
    (hg : Tendsto (fun x => g x / t x) l (𝓝 b))
    (C : ℝ) (h : ∀ᶠ x in l, f x ≤ g x + C) : a ≤ b := by
  have hu := hg.add (ht.const_div_atTop C)
  rw [add_zero] at hu
  refine le_of_tendsto_of_tendsto hf hu ?_
  filter_upwards [h, ht.eventually (eventually_ge_atTop 0)] with x h hx
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hx

lemma slope_congr (ht : Tendsto t l atTop)
    (hg : Tendsto (fun x => g x / t x) l (𝓝 b))
    (C : ℝ) (h : ∀ᶠ x in l, |f x - g x| ≤ C) :
    Tendsto (fun x => f x / t x) l (𝓝 b) := by
  have hs : Tendsto (fun x => f x / t x - g x / t x) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (ht.const_div_atTop C)
    filter_upwards [h, ht.eventually (eventually_ge_atTop 0)] with x h hx
    rw [norm_eq_abs, ← sub_div, abs_div, abs_of_nonneg hx]
    exact div_le_div_of_nonneg_right h hx
  simpa only [sub_add_cancel, zero_add] using hs.add hg

lemma slope_linear (ht : Tendsto t l atTop) (b : ℝ) :
    Tendsto (fun x => b * t x / t x) l (𝓝 b) :=
  tendsto_const_nhds.congr'
    ((ht.eventually (eventually_gt_atTop 0)).mono
      fun _ hx => (mul_div_cancel_right₀ b hx.ne').symm)
lemma slope_ordinate {f : X → ℕ → ℝ} {α : ℕ → ℝ} {k : ℕ}
    (h : ∀ i < k, Tendsto (fun x => f x i / t x) l (𝓝 (α i))) :
    Tendsto (fun x => ordinate (f x) k / t x) l (𝓝 (ordinate α k)) := by
  simp_rw [ordinate, Finset.sum_div]
  exact tendsto_finsetSum _ (fun i hi => h i (Finset.mem_range.mp hi))

end

namespace TestSystem

variable [Fintype d] {A : TestSystem S d} {t u : ℕ → ℝ} {α β γ : ℕ → ℝ}

lemma Profile.ordinate_limit (h : A.Profile t α) {k : ℕ} (hk : k ≤ Fintype.card d) :
    Tendsto (fun n => ordinate (A.minimum (t n)) k / t n) atTop (𝓝 (ordinate α k)) :=
  slope_ordinate fun i hi => h.tendsto i (hi.trans_le hk)

lemma Profile.comp (h : A.Profile t α) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    A.Profile (t ∘ φ) α :=
  ⟨h.times.comp hφ, fun i hi => (h.tendsto i hi).comp hφ, h.mono, h.sum⟩

variable [Gauge.MinkowskiLaws.{0,0}]

lemma profile_of_limits (ht : Tendsto t atTop atTop)
    (h : ∀ i < Fintype.card d, Tendsto (fun n => A.minimum (t n) i / t n) atTop (𝓝 (α i))) :
    A.Profile t α where
  times := ht
  tendsto := h
  mono := by
    intro i hi j hj hij
    refine le_of_tendsto_of_tendsto (h i hi) (h j hj) ?_
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n hn
    exact div_le_div_of_nonneg_right (A.minimum_mono (t n) hi hj hij) hn
  sum := by
    obtain ⟨C,hC⟩ := A.minsum
    refine tendsto_nhds_unique (slope_ordinate h) (slope_congr ht (slope_linear ht _) C ?_)
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n hn
    exact hC _ hn

lemma profile (A : TestSystem S d) (ht : Tendsto t atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ α, A.Profile (t ∘ φ) α := by
  obtain ⟨C,_,hC⟩ := A.minimum_linear
  let f (n : ℕ) (i : Fin (Fintype.card d)) := A.minimum (t n) i.val / t n
  have hbd : ∀ᶠ n in atTop, f n ∈ Set.Icc (fun _ => -C) (fun _ => C) := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
    have hp : 0 < t n := zero_lt_one.trans_le hn
    have hi (i) : |f n i| ≤ C := by
      unfold f
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      exact hC _ hn _ i.isLt
    exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩
  obtain ⟨α,_,φ,hφ,h⟩ := isCompact_Icc.tendsto_subseq' hbd.frequently
  refine ⟨φ,hφ,fun i => if hi : i < Fintype.card d then α ⟨i,hi⟩ else 0,
    profile_of_limits (ht.comp hφ.tendsto_atTop) (fun i hi => ?_)⟩
  rw [dite_eq_left hi]
  exact tendsto_pi_nhds.mp h ⟨i,hi⟩

lemma exists_profile (A : TestSystem S d) : ∃ t α, A.Profile t α := by
  obtain ⟨_,_,α,h⟩ := A.profile tendsto_natCast_atTop_atTop
  exact ⟨_,α,h⟩

lemma HasLimits.profile (h : A.HasLimits γ) (ht : Tendsto t atTop atTop) :
    A.Profile t γ :=
  profile_of_limits ht fun i hi => (h i hi).comp ht

lemma HasLimits.mono (h : A.HasLimits γ) :
    MonotoneOn γ (Set.Iio (Fintype.card d)) :=
  (h.profile tendsto_natCast_atTop_atTop).mono

lemma limit_of_profiles {a : ℝ} {i} (hi : i < Fintype.card d)
    (h : ∀ t α, A.Profile t α → α i = a) :
    Tendsto (fun t => A.minimum t i / t) atTop (𝓝 a) := by
  apply tendsto_of_subseq_tendsto
  intro t ht
  obtain ⟨φ,_,α,hα⟩ := A.profile ht
  rw [← h _ _ hα]
  exact ⟨φ,hα.tendsto i hi⟩

lemma converges_of_profile_le
    (h : ∀ t u α β, A.Profile t α → A.Profile u β →
      ∀ i < Fintype.card d, α i ≤ β i) :
    A.Converges := by
  obtain ⟨t,α,hα⟩ := A.exists_profile
  exact ⟨α,fun i hi => limit_of_profiles hi fun _ _ hβ =>
    le_antisymm (h _ _ _ _ hβ hα i hi) (h _ _ _ _ hα hβ i hi)⟩

lemma divergence (A : TestSystem S d) (h : ¬ A.Converges) :
    ∃ (t u : ℕ → ℝ) (α β : ℕ → ℝ) (k : ℕ),
      A.Profile t α ∧ A.Profile u β ∧
      0 < k ∧ k < Fintype.card d ∧ α (k - 1) < α k ∧ ordinate α k < ordinate β k := by
  by_contra hc
  apply h
  have hle {t u α β} (hp : A.Profile t α) (hq : A.Profile u β)
      {i} (hi : i ≤ Fintype.card d) : ordinate β i ≤ ordinate α i := by
    refine ordinate_le hq.mono (fun k hv => ?_) hi
    by_cases hz : k = 0
    · simp [hz]
    by_cases hn : k = Fintype.card d
    · rw [hn, hp.sum, hq.sum]
    exact le_of_not_gt fun hlt => hc ⟨t,u,α,β,k,hp,hq,Nat.pos_of_ne_zero hz,
      lt_of_le_of_ne hv.1 hn, (hv.2.resolve_left hz).resolve_left hn, hlt⟩
  exact converges_of_profile_le fun _ _ _ _ hp hq _ hi =>
    (ordinate_injective (fun k hk => le_antisymm (hle hq hp hk) (hle hp hq hk)) hi).le

/-! ## Data points -/

variable {U : Submodule K (d → K)}

lemma Profile.le_restrict (h : A.Profile t α)
    (hr : (A.restrict U).Profile t β) {i} (hi : i < finrank K U) :
    α i ≤ β i := by
  obtain ⟨C,hC⟩ := A.minimum_le_restrict U
  refine slope_le h.times (h.tendsto i (hi.trans_le (dim_le U)))
    (hr.tendsto i (by rwa [Fintype.card_fin])) C ?_
  filter_upwards [h.times.eventually (eventually_ge_atTop 0)] with n hn
  exact hC _ hn i hi

lemma Profile.le_cost (h : A.Profile t α) (U : Submodule K (d → K)) :
    ordinate α (finrank K U) ≤ A.cost U := by
  obtain ⟨φ,hφ,β,hr⟩ := (A.restrict U).profile h.times
  rw [← cost_restrict, ← hr.sum, Fintype.card_fin]
  exact Finset.sum_le_sum fun _ hi =>
    (h.comp hφ.tendsto_atTop).le_restrict hr (Finset.mem_range.mp hi)

lemma Profile.first_bound (h : A.Profile t α) (U : Submodule K (d → K))
    (hu : 0 < finrank K U) :
    α 0 ≤ A.cost U / finrank K U := by
  rw [le_div_iff₀' (by exact_mod_cast hu : (0:ℝ) < finrank K U)]
  have he : (∑ _i ∈ Finset.range (finrank K U), α 0) =
      (finrank K U : ℝ) * α 0 := by simp
  rw [← he]
  refine le_trans ?_ (h.le_cost U)
  refine Finset.sum_le_sum fun i hi => h.mono (show 0 < _ from hu.trans_le (dim_le U))
    (show i < _ from (Finset.mem_range.mp hi).trans_le (dim_le U)) (Nat.zero_le i)

lemma HasLimits.le_cost (h : A.HasLimits γ) (U : Submodule K (d → K)) :
    ordinate γ (finrank K U) ≤ A.cost U :=
  (h.profile tendsto_natCast_atTop_atTop).le_cost U

lemma HasLimits.restrict (h : A.HasLimits γ)
    (hu : A.cost U = ordinate γ (finrank K U)) :
    (A.restrict U).HasLimits γ := by
  intro i hi
  refine limit_of_profiles hi fun t β hr => ?_
  have he : ordinate γ (finrank K U) = ordinate β (finrank K U) := by
    rw [← hu, ← cost_restrict, ← hr.sum, Fintype.card_fin]
  apply Eq.symm
  rw [Fintype.card_fin] at hi
  exact (Finset.sum_eq_sum_iff_of_le
    (fun j hj => (h.profile hr.times).le_restrict hr (Finset.mem_range.mp hj))).mp
    he i (Finset.mem_range.mpr hi)

end TestSystem

lemma room_before {n : ℕ} {γ : ℕ → ℝ} {s : ℝ} (h : ∀ i < n, γ i < s) :
    ∃ a < s, ∀ i < n, γ i < a := by
  obtain ⟨u,hu,hu'⟩ := gap_after (fun i => -γ i) n (-s)
  obtain ⟨b,hb,hbu⟩ := exists_between hu
  exact ⟨-b, neg_lt.mp hb, fun i hi =>
    lt_neg.mpr (hbu.trans_le (hu' i hi (neg_lt_neg (h i hi))))⟩

lemma eventually_below_nat {X : Type*} {l : Filter X} {p : X → ℕ → Prop} {n : ℕ}
    (h : ∀ i < n, ∀ᶠ x in l, p x i) :
    ∀ᶠ x in l, ∀ i < n, p x i :=
  (eventually_all_finite (p := fun i x => p x i) (Set.finite_Iio n)).mpr h

namespace TestSystem

variable [Fintype d] {A : TestSystem S d} {t : ℕ → ℝ} {α γ : ℕ → ℝ}
  {U : Submodule K (d → K)} {s : ℝ}
  [Gauge.MinkowskiLaws.{0,0}]

lemma HasLimits.full (h : A.HasLimits γ) (hs : ∀ i < Fintype.card d, γ i < s) :
    ∀ᶠ t in atTop, A.low t (s * t) = ⊤ := by
  have : ∀ᶠ t in atTop, ∀ i < Fintype.card d, A.minimum t i < s * t :=
    eventually_below_nat fun i hi => slope_lt_eventually tendsto_id (h i hi) (hs i hi)
  exact this.mono fun t ht => A.low_top t (fun i hi => (ht i hi).le)

lemma HasLimits.le_low (h : A.HasLimits γ)
    (hu : A.cost U = ordinate γ (finrank K U)) (hs : ∀ i < finrank K U, γ i < s) :
    ∀ᶠ t in atTop, U ≤ A.low t (s * t) := by
  obtain ⟨a,ha,hlt⟩ := room_before hs
  have hf := (h.restrict hu).full (s := a) (by rwa [Fintype.card_fin])
  filter_upwards [hf, (A.pulls_incl U).eventually_map_low ha] with t he hm
  rwa [he, Submodule.map_top, range_incl] at hm

/-! ## Dimensions for stable hulls -/

lemma StableHull.profile_cut (hu : A.StableHull s U)
    (h : A.Profile t α) {i} (hi : i < Fintype.card d) :
    α i ≤ s ↔ i < finrank K U := by
  constructor
  · intro hs
    obtain ⟨δ,hδ,he⟩ := hu.upper
    have hlt := hs.trans_lt (lt_add_of_pos_right _ hδ)
    obtain ⟨n,hn,hn'⟩ :=
      ((slope_lt_eventually h.times (h.tendsto i hi) hlt).and
        (h.times.eventually he)).exists
    exact ((A.minimum_le_iff _ hi).mp hn.le).trans_le (Submodule.finrank_mono hn')
  · intro hiu
    by_contra! hc
    obtain ⟨a,hsa,hlt⟩ := exists_between hc
    obtain ⟨n,hn,hn'⟩ :=
      ((lt_slope_eventually h.times (h.tendsto i hi) hlt).and
        (h.times.eventually (hu.lower a hsa))).exists
    exact hn.not_ge (A.minimum_le _ (hiu.trans_le (Submodule.finrank_mono hn')))

lemma converges_of_stable (h : ∀ s, ∃ U, A.StableHull s U) : A.Converges := by
  refine converges_of_profile_le fun _ _ _ β hp hq i hi => ?_
  obtain ⟨U,hu⟩ := h (β i)
  exact (hu.profile_cut hp hi).mpr ((hu.profile_cut hq hi).mp le_rfl)

lemma StableHull.cut (hu : A.StableHull s U)
    (h : A.HasLimits γ) {i} (hi : i < Fintype.card d) :
    γ i ≤ s ↔ i < finrank K U :=
  hu.profile_cut (h.profile tendsto_natCast_atTop_atTop) hi

lemma StableHull.dim (hu : A.StableHull s U) (h : A.HasLimits γ) :
    finrank K U = numSlopesLE (Fintype.card d) γ s :=
  ((numSlopesLE_eq_iff h.mono (dim_le U)).mpr (fun _ hi => hu.cut h hi)).symm

lemma StableHull.cost (hu : A.StableHull s U) (h : A.HasLimits γ) :
    A.cost U = ordinate γ (finrank K U) := by
  refine le_antisymm ?_ (h.le_cost U)
  obtain ⟨t,β,hr⟩ := (A.restrict U).exists_profile
  obtain ⟨δ,hδ,he⟩ := hu.upper
  obtain ⟨C,hC⟩ := A.restrict_minimum_le U
  rw [← cost_restrict, ← hr.sum, Fintype.card_fin]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hid := hi.trans_le (dim_le U)
  refine slope_le hr.times (hr.tendsto i (by rwa [Fintype.card_fin]))
    ((h.profile hr.times).tendsto i hid) C ?_
  have hlt := ((hu.cut h hid).mpr hi).trans_lt (lt_add_of_pos_right s hδ)
  apply hr.times.eventually (p := fun t => (A.restrict U).minimum t i ≤ A.minimum t i + C)
  filter_upwards [he, slope_lt_eventually tendsto_id (h i hid) hlt] with r he hlt
  exact hC r i hid ((A.low_mono r hlt.le).trans he)

lemma StableHull.score_eq (hu : A.StableHull s U) (h : A.HasLimits γ) :
    score A.cost s U = posSum γ (Fintype.card d) s := by
  rw [score, hu.cost h, hu.dim h, posSum_eq h.mono]

lemma StableHull.face (hu : A.StableHull s U) (h : A.HasLimits γ) :
    HasFace A.cost γ s U where
  dim_eq := hu.dim h
  score_eq := hu.score_eq h
  le W := (score_le_posSum (h.le_cost W) s).trans_eq (hu.score_eq h).symm
  greatest {W} he := by
    obtain ⟨hc,hγ,_⟩ := of_score_eq_posSum (h.le_cost W) (he.trans (hu.score_eq h))
    obtain ⟨δ,hδ,hup⟩ := hu.upper
    have hlo := h.le_low hc (fun i hi => (hγ i hi).trans_lt (lt_add_of_pos_right _ hδ))
    obtain ⟨_,hl,hr⟩ := (hlo.and hup).exists
    exact hl.trans hr

/-! ## Eventual constancy -/

omit [Gauge.MinkowskiLaws.{0,0}] in
private lemma constant_chain {X : Type*} (F : ℝ → X) {T : ℝ}
    (step : ∀ u v, T ≤ u → u ≤ v → v ≤ u + 1 → F v = F u) :
    ∀ᶠ t in atTop, F t = F T := by
  have he (n : ℕ) : F (T + n) = F T := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (step _ _ (le_add_of_nonneg_right (Nat.cast_nonneg n))
        (le_add_of_nonneg_right zero_le_one) le_rfl).trans ih
  filter_upwards [eventually_ge_atTop T] with t ht
  let n := ⌊t - T⌋₊
  refine (step (T + n) t (le_add_of_nonneg_right (Nat.cast_nonneg n)) ?_ ?_).trans (he n)
  · rw [← le_sub_iff_add_le']
    exact Nat.floor_le (sub_nonneg.mpr ht)
  · rw [add_assoc, ← sub_le_iff_le_add']
    exact (Nat.lt_floor_add_one _).le

omit [Gauge.MinkowskiLaws.{0,0}] in
lemma low_constant (A : TestSystem S d) {a b : ℝ} {g : ℕ} (hab : a < b)
    (ha : ∀ᶠ t in atTop, finrank K (A.low t (a*t)) = g)
    (hb : ∀ᶠ t in atTop, finrank K (A.low t (b*t)) = g) :
    ∃ U, ∀ᶠ t in atTop, A.low t (a*t) = U := by
  obtain ⟨C,hC,h⟩ := A.ht_lip
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (ha.and (hb.and (eventually_add_lt_slope hab (|a| + C))))
  have eq (u v) (hu : T ≤ u) (huv : u ≤ v) (hv : v ≤ u + 1) :
      A.low v (a*v) = A.low u (b*u) := by
    refine Submodule.eq_of_le_of_finrank_eq (low_le fun x _ hx => mem_low ?_)
      ((hT v (hu.trans huv)).1.trans (hT u hu).2.1.symm)
    have huv' : |u - v| ≤ 1 := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]; linarith
    have hv' : a*v ≤ a*u + |a| := by
      rw [← sub_le_iff_le_add', ← mul_sub]
      exact (mul_le_mul_of_nonneg_right (le_abs_self a) (sub_nonneg.mpr huv)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (by linarith))
    apply (h u v x).trans
    refine (add_le_add (hx.trans hv') (mul_le_of_le_one_right hC huv')).trans ?_
    rw [add_assoc]
    exact (hT u hu).2.2.le
  refine ⟨_, constant_chain (fun t => A.low t (a*t)) (T := T) (fun u v hu huv hv => ?_)⟩
  exact (eq u v hu huv hv).trans
    (eq u u hu le_rfl (le_add_of_nonneg_right zero_le_one)).symm
lemma HasLimits.cut_dim (h : A.HasLimits γ) {a} (ha : s < a)
    (hgap : ∀ i < Fintype.card d, s < γ i → a < γ i) :
    ∀ᶠ t in atTop, finrank K (A.low t (a*t)) = numSlopesLE (Fintype.card d) γ s := by
  have he : ∀ᶠ t in atTop, ∀ i < Fintype.card d, A.minimum t i ≤ a*t ↔ γ i ≤ s := by
    refine eventually_below_nat fun i hi => ?_
    rcases le_or_gt (γ i) s with hle|hgt
    · filter_upwards [slope_lt_eventually tendsto_id (h i hi) (hle.trans_lt ha)] with t ht
      exact iff_of_true ht.le hle
    · filter_upwards [lt_slope_eventually tendsto_id (h i hi) (hgap i hi hgt)] with t ht
      exact iff_of_false ht.not_ge hgt.not_ge
  filter_upwards [he] with t ht
  exact ((numSlopesLE_eq_iff h.mono (dim_le _)).mpr fun i hi =>
    (ht i hi).symm.trans (A.minimum_le_iff t hi)).symm

lemma HasLimits.stable (h : A.HasLimits γ) (s : ℝ) : ∃ U, A.StableHull s U := by
  obtain ⟨u,hsu,hgap⟩ := gap_after γ (Fintype.card d) s
  obtain ⟨b,hsb,hbu⟩ := exists_between hsu
  obtain ⟨a,hsa,hab⟩ := exists_between hsb
  have hd (c : ℝ) (hc : s < c) (hcu : c < u) :=
    h.cut_dim hc (fun i hi hlt => hcu.trans_le (hgap i hi hlt))
  have ha := hd a hsa (hab.trans hbu)
  obtain ⟨U,hu⟩ := A.low_constant hab ha (hd b hsb hbu)
  refine ⟨U,stableHull_of_agrees hsa fun c hc => ?_⟩
  filter_upwards [hu, ha, hd c hc.1 (hc.2.trans_lt (hab.trans hbu)),
    eventually_ge_atTop (0:ℝ)] with t hu ha hc' ht
  exact (Submodule.eq_of_le_of_finrank_eq
    (A.low_mono t (mul_le_mul_of_nonneg_right hc.2 ht)) (hc'.trans ha.symm)).trans hu

lemma converges_iff_stable (A : TestSystem S d) :
    A.Converges ↔ ∀ s, ∃ U, A.StableHull s U :=
  ⟨fun ⟨_,h⟩ => h.stable, converges_of_stable⟩

lemma Converges.stableHull (h : A.Converges) (s : ℝ) :
    ∃ U, IsLargest A.cost s U ∧ A.StableHull s U := by
  obtain ⟨γ,h⟩ := h
  obtain ⟨U,hu⟩ := h.stable s
  exact ⟨U,(hu.face h).toIsLargest,hu⟩

lemma Converges.retract [Fintype e] {B : TestSystem S e}
    (h : B.Converges)
    (f : (d → K) →ₗ[K] (e → K)) (g : (e → K) →ₗ[K] (d → K))
    (hr : g.comp f = LinearMap.id) (hf : A.Pulls B f) (hg : B.Pulls A g) :
    A.Converges := by
  refine converges_of_stable fun s => ?_
  obtain ⟨U,hu⟩ := B.converges_iff_stable.mp h s
  exact ⟨_,hu.retract f g hr hf hg⟩

/-! ## The polygon conclusions -/

lemma StableHull.span (hu : A.StableHull s U) :
    ∀ᶠ t in atTop, ∀ b, A.Realizes t b →
      Submodule.span K (b '' {i | i.val < finrank K U}) = U := by
  obtain ⟨a,ha,h⟩ := hu.agrees
  filter_upwards [h a ⟨ha,le_rfl⟩] with t ht b hb
  rw [← ht]
  refine Eq.trans ?_ (hb.low (a*t)).symm
  have he : {i : Fin (Fintype.card d) | i.val < finrank K (A.low t (a*t))} =
      {i | A.minimum t i.val ≤ a*t} :=
    Set.ext fun i => (A.minimum_le_iff t i.isLt).symm
  rw [he]

lemma StableHull.unique_cost (hu : A.StableHull s U) (h : A.HasLimits γ)
    (W : Submodule K (d → K)) (hd : finrank K W = finrank K U)
    (hc : A.cost W = ordinate γ (finrank K U)) :
    W = U := by
  refine Submodule.eq_of_le_of_finrank_eq ((hu.face h).greatest ?_) hd
  rw [score, score, hd, hc, hu.cost h]

lemma HasLimits.polygon (h : A.HasLimits γ) : A.PolygonConclusions γ where
  mono := h.mono
  le := h.le_cost
  attains hv := by
    obtain ⟨s,hs⟩ := hv.exists_cut h.mono
    obtain ⟨U,hu⟩ := h.stable s
    rw [← hs, ← hu.dim h]
    exact ⟨U,rfl,hu.cost h⟩
  vertex hv := by
    obtain ⟨s,hs⟩ := hv.exists_cut h.mono
    obtain ⟨U,hu⟩ := h.stable s
    rw [← hs, ← hu.dim h]
    exact ⟨U,rfl,hu.cost h,hu.unique_cost h,hu.span⟩

lemma Converges.generic (h : A.Converges) : A.Generic := by
  intro t ht x hx hesc s hs
  have hdim : 0 < Fintype.card d := by
    obtain ⟨n,hn⟩ := hx.exists
    contrapose! hn
    exact funext fun i => False.elim (hn.not_gt (Fintype.card_pos_iff.mpr ⟨i⟩))
  obtain ⟨U,hu,hull⟩ := h.stableHull s
  have hproper : U ≠ ⊤ := by
    intro he
    have hle := hu.le ⊥
    rw [he, score, finrank_bot, cost_bot, score, finrank_top,
      finrank_fintype_fun_eq_card, Nat.cast_zero, mul_zero, sub_zero, sub_nonneg] at hle
    rw [lt_div_iff₀ (by exact_mod_cast hdim : (0:ℝ) < Fintype.card d)] at hs
    exact hs.not_ge hle
  obtain ⟨δ,hδ,hup⟩ := hull.upper
  filter_upwards [ht.eventually hup, ht.eventually (eventually_gt_atTop 0),
    hesc U hproper] with n hup ht' hn
  rw [le_div_iff₀ ht']
  exact le_of_not_gt fun hlt => hn (hup (mem_low (hlt.le.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ.le) ht'.le))))

end TestSystem
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_BoxCount
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Boxes from convergence

Adelic counts, containment, spanning, and box minima under the hypothesis
of convergence of the system. We apply Arith bounds to the boxes,
using shifted systems to allow for row perturbations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d : Type}

open Gauge

variable [Fintype d]

namespace TestSystem

variable (A : TestSystem S d)

omit [Fintype d] in
lemma mag_shift (e t : ℝ) :
    (A.shift e).mag t = fun v x =>
      exp (S.fill (fun _ => -(e*t)) v) * A.mag t v x := by
  ext v x
  by_cases hv : v ∈ S
  · rw [mag_eq_test _ _ hv, A.mag_eq_test _ hv, Marks.fill, dite_eq_left hv,
      Tests.mag_iSup, Tests.mag_iSup, Real.mul_iSup_of_nonneg (exp_pos _).le]
    refine iSup_congr fun i => ?_
    rw [← mul_assoc, ← exp_add, neg_add_eq_sub, ← sub_mul]
    rfl
  · rw [mag_unmarked _ _ hv, A.mag_unmarked _ hv, S.fill_zero _ hv, exp_zero, one_mul]

lemma ht_shift (e t : ℝ) {x} (hx : x ≠ 0) :
    (A.shift e).ht t x = A.ht t x - S.mass * e * t := by
  change _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.height ((A.shift e).mag t) _ = _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.height (A.mag t) _ - _
  rw [mag_shift, (A.good t).height_scale (S.light_fill _) hx, S.mean_fill_const,
    mul_neg, ← mul_assoc, sub_eq_add_neg]

omit [Fintype d] in
lemma box_exp (t s e : ℝ) :
    A.box (exp t) s e = ball ((A.shift e).mag t) (s * t) := by
  ext x
  rw [box, Set.mem_ofPred, log_exp, mag_shift, mem_ball]
  refine forall_congr' fun v => ?_
  by_cases hv : v ∈ S
  · rw [Marks.fill, dite_eq_left hv, exp_neg, inv_mul_le_iff₀ (exp_pos _), ← exp_add]
    by_cases ha : v.IsInf
    · rw [ite_eq_left ha, arch_eq (show IsArch v from ha), ← exp_mul, ← add_mul]
      ring_nf
    · rw [ite_eq_right ha, ite_eq_left hv, arch_eq_zero (show ¬ IsArch v from ha), add_zero, ← exp_mul,
        mul_comm t e]
  · have ha : ¬ v.IsInf := fun h => hv (S.mem_of_isInf h)
    rw [ite_eq_right ha, ite_eq_right hv, S.fill_zero _ hv, exp_zero, one_mul,
      arch_eq_zero (show ¬ IsArch v from ha), exp_zero]

lemma box_exp_nonempty (t s e : ℝ) : (A.box (exp t) s e).Nonempty := by
  rw [box_exp]
  refine ⟨0,fun v => ?_⟩
  rw [mag_zero]
  exact (exp_pos _).le
variable [MinkowskiLaws.{0,0}]

lemma minimum_shift (e t : ℝ) {i} (hi : i < Fintype.card d) :
    (A.shift e).minimum t i = A.minimum t i - S.mass * e * t := by
  apply le_antisymm
  · rw [sub_eq_add_neg]
    exact minimum_le_add (fun x hx => (ht_shift A e t hx).le) hi
  · rw [sub_le_iff_le_add]
    exact minimum_le_add (fun x hx => by rw [ht_shift A e t hx, sub_add_cancel]) hi

lemma box_exp_finite (t s e : ℝ) : (A.box (exp t) s e).Finite := by
  rw [box_exp]
  exact MinkowskiLaws.finite ((A.shift e).good t) _

lemma box_upper (t s e : ℝ) :
    Submodule.span K (A.box (exp t) s e) ≤ A.low t ((s + S.mass * e) * t) := by
  rw [box_exp, Submodule.span_le]
  intro x hx
  by_cases hx0 : x = 0
  · subst x; exact Submodule.zero_mem _
  have hle : (A.shift e).ht t x ≤ s * t :=
    MinkowskiLaws.height_le ((A.shift e).good t) hx hx0
  rw [ht_shift A e t hx0, sub_le_iff_le_add, ← add_mul] at hle
  exact mem_low hle

lemma box_lower : ∃ C : ℝ, ∀ t s e,
    A.low t ((s + S.mass * e) * t - C) ≤ Submodule.span K (A.box (exp t) s e) := by
  obtain ⟨C,hC⟩ := uniform_representative S d
  refine ⟨C,fun t s e => low_le fun x hx hle => ?_⟩
  obtain ⟨c,hc,hm⟩ := hC (A.shift e) t x
  rw [box_exp]
  rw [add_mul] at hle
  have hle' : (A.shift e).ht t x + C ≤ s * t := by
    rw [ht_shift A e t hx]
    linarith
  refine (Submodule.smul_mem_iff _ hc).mp (Submodule.subset_span ?_)
  exact fun v => (hm v).trans (exp_le_exp.mpr (arch_mono v hle'))

lemma eventually_box_upper {s b δ : ℝ} (h : s + S.mass * δ ≤ b) :
    ∀ᶠ t in atTop, Submodule.span K (A.box (exp t) s δ) ≤ A.low t (b * t) :=
  (eventually_ge_atTop (0:ℝ)).mono fun t ht =>
    (A.box_upper t s δ).trans (A.low_mono t (mul_le_mul_of_nonneg_right h ht))

lemma eventually_box_lower {a s δ : ℝ} (h : a + S.mass * δ < s) :
    ∀ᶠ t in atTop, A.low t (a * t) ≤ Submodule.span K (A.box (exp t) s (-δ)) := by
  obtain ⟨C,hC⟩ := A.box_lower
  rw [← lt_sub_iff_add_lt, sub_eq_add_neg, ← mul_neg] at h
  exact (eventually_add_lt_slope h C).mono fun t ht =>
    (A.low_mono t (le_sub_iff_add_le.mpr ht.le)).trans (hC t s _)

/-! ## Counts -/

lemma log_box_estimate :
    ∃ C : ℝ, ∀ t s e,
      |log (A.box (exp t) s e).ncard / finrank ℚ K -
        posSum (A.minimum t) (Fintype.card d) ((s + S.mass * e) * t)| ≤ C := by
  obtain ⟨E,hE⟩ := rounds S d
  refine ⟨(Fintype.card d : ℝ) * loss (Fintype.card d) E, fun t s e => ?_⟩
  have h := MinkowskiLaws.log_count ((A.shift e).good t) (hE _ t) (s * t)
  rw [← box_exp, finrank_fintype_fun_eq_card, minHeight_eq] at h
  convert h using 3
  all_goals try with_reducible_and_instances rfl
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [A.minimum_shift e t (Finset.mem_range.mp hi), max_comm, sub_sub_eq_add_sub, ← add_mul]

variable {A} {γ : ℕ → ℝ}

omit [MinkowskiLaws.{0,0}] in
lemma HasLimits.pos_sum (h : A.HasLimits γ) (s : ℝ) :
    Tendsto (fun t => posSum (A.minimum t) (Fintype.card d) (s * t) / t)
      atTop (𝓝 (posSum γ (Fintype.card d) s)) := by
  simp_rw [posSum, Finset.sum_div]
  refine tendsto_finsetSum _ fun i hi => ?_
  refine (((slope_linear tendsto_id s).sub (h i (Finset.mem_range.mp hi))).max
    (tendsto_const_nhds (x := (0:ℝ)))).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  dsimp
  rw [← max_div_div_right ht, sub_div, zero_div]

lemma HasLimits.log_box (h : A.HasLimits γ) (s e : ℝ) :
    Tendsto (fun t => log (A.box (exp t) s e).ncard / t)
      atTop (𝓝 (finrank ℚ K * posSum γ (Fintype.card d) (s + S.mass * e))) := by
  obtain ⟨C,hC⟩ := A.log_box_estimate
  have hl := slope_congr tendsto_id (h.pos_sum (s + S.mass * e)) C
    (Eventually.of_forall (fun t => hC t s e))
  refine (hl.const_mul (finrank ℚ K : ℝ)).congr fun t => ?_
  have hn : (finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (_root_.Module.finrank_pos (R := ℚ) (M := K)).ne'
  rw [← mul_div_assoc, mul_div_cancel₀ _ hn, id_eq]
lemma HasLimits.box_count (h : A.HasLimits γ) (s : ℝ) :
    HasCount (fun H => A.box H s) (finrank ℚ K * posSum γ (Fintype.card d) s) := by
  intro ε hε
  let a := (finrank ℚ K : ℝ) * posSum γ (Fintype.card d) s
  let f (e : ℝ) := (finrank ℚ K : ℝ) * posSum γ (Fintype.card d) (s + S.mass * e)
  have hc : Continuous f := by unfold f posSum; fun_prop
  have hf : f 0 = a := by simp [a,f]
  have ht : Tendsto f (𝓝[>] 0) (𝓝 a) := by rw [← hf]; exact hc.continuousWithinAt
  have ht' : Tendsto (fun e => f (-e)) (𝓝[>] 0) (𝓝 a) := by
    rw [← (show f (-0) = a from (neg_zero (G := ℝ)).symm ▸ hf)]
    exact (hc.comp continuous_neg).continuousWithinAt
  obtain ⟨δ,hδ,hl,hr⟩ : ∃ δ : ℝ, 0 < δ ∧ a - ε < f (-δ) ∧ f δ < a + ε :=
    ((eventually_mem_nhdsWithin).and ((ht'.eventually (lt_mem_nhds (sub_lt_self a hε))).and
      (ht.eventually (gt_mem_nhds (lt_add_of_pos_right a hε))))).exists
  refine ⟨δ,hδ,?_⟩
  rw [← map_exp_atTop, eventually_map]
  filter_upwards [lt_slope_eventually tendsto_id (h.log_box s _) hl,
    slope_lt_eventually tendsto_id (h.log_box s _) hr] with t hlo hup T hsub hsup
  have hT := (A.box_exp_finite t s δ).subset hsup
  have hp (e : ℝ) : 0 < ((A.box (exp t) s e).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (A.box_exp_finite t s e)).mpr (A.box_exp_nonempty t s e)
  refine ⟨hT,le_trans ?_ (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hT)),
    le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard hsup (A.box_exp_finite ..))) ?_⟩
  · rw [← exp_mul, mul_comm t, ← le_log_iff_exp_le (hp _)]
    exact hlo.le
  · rw [← exp_mul, mul_comm t, ← log_le_iff_le_exp (hp _)]
    exact hup.le

/-! ## Spans and conclusions -/

lemma StableHull.boxFace {U : Submodule K (d → K)} {s : ℝ}
    (hu : A.StableHull s U) (h : A.HasLimits γ) :
    HasBoxFace id A.box (finrank ℚ K) A.cost γ s U where
  toHasFace := hu.face h
  count := by
    rw [hu.score_eq h]
    exact h.box_count s
  upper := by
    obtain ⟨ε,hε,he⟩ := hu.upper
    obtain ⟨δ,hδ,hsl⟩ := S.exists_slack (lt_add_of_pos_right s hε)
    refine ⟨δ,hδ,?_⟩
    rw [← map_exp_atTop, eventually_map]
    have hle : s + S.mass * δ ≤ s + ε := by linarith
    filter_upwards [he, A.eventually_box_upper hle] with t he hle
    rw [Set.image_id]
    exact hle.trans he
  lower r hr := by
    have hlt (i) (hi : i < finrank K U) : γ i < r := by
      have hid := hi.trans_le (dim_le U)
      exact hr i hid ((hu.cut h hid).mpr hi)
    obtain ⟨a,ha,hlt'⟩ := room_before hlt
    obtain ⟨δ,hδ,hsl⟩ := S.exists_slack ha
    refine ⟨δ,hδ,?_⟩
    rw [← map_exp_atTop, eventually_map]
    have hsl' : a + S.mass * δ < r := by linarith
    filter_upwards [h.le_low (hu.cost h) hlt', A.eventually_box_lower hsl'] with t hl hr
    rw [Set.image_id]
    exact hl.trans hr

lemma HasLimits.faces (h : A.HasLimits γ) (s) : ∃ U, A.FaceConclusions γ s U := by
  obtain ⟨U,hu⟩ := h.stable s
  exact ⟨U,hu.boxFace h,hu⟩

lemma HasLimits.boxMinima (h : A.HasLimits γ) : HasBoxMinima id A.box γ where
  past i hi ε hε := by
    obtain ⟨δ,hδ,hsl⟩ := S.exists_slack (lt_add_of_pos_right (γ i) hε)
    have hsl' : γ i - ε + S.mass * δ ≤ γ i - δ := by linarith
    refine ⟨δ,hδ,?_⟩
    rw [← map_exp_atTop, eventually_map]
    filter_upwards [A.eventually_box_lower hsl, A.eventually_box_upper hsl',
      slope_lt_eventually tendsto_id (h i hi) (lt_add_of_pos_right _ hδ),
      lt_slope_eventually tendsto_id (h i hi) (sub_lt_self _ hδ)]
      with t hlow hupp hlt hgt
    rw [Set.image_id, Set.image_id]
    constructor
    · exact ((A.minimum_le_iff t hi).mp hlt.le).trans_le (Submodule.finrank_mono hlow)
    · exact (Submodule.finrank_mono hupp).trans
        (not_lt.mp fun hc => hgt.not_ge (A.minimum_le _ hc))

end TestSystem

theorem AdelicBoxTheorem.assemblyStep [Gauge.MinkowskiLaws.{0,0}] (p : PolygonTheorem) :
    AdelicBoxTheorem := by
  intro K _ _ S E hj d _ A hA
  obtain ⟨γ,h⟩ := ((p.equivs E).2.mp ((p.equivs E).1.mp hj)) d A hA
  exact ⟨γ,h,h.polygon,h.faces,h.boxMinima⟩

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Escape
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Escape from proper subspaces

Linear algebra of escape. Every sequence in a finite-dimensional
space admits a subsequence escaping within some subspace. Extracting
an escaping sequence from failures of finite-union containment.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function Filter

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {d : Type}

namespace Escapes

variable {X Y : Type} {x : X → V} {l : Filter X}

lemma comp (h : Escapes K x l) {g : Y → X} {l' : Filter Y} (hg : Tendsto g l' l) :
    Escapes K (x ∘ g) l' :=
  fun U hU => hg.eventually (h U hU)

lemma eval_ne (h : Escapes K x l) {f : V →ₗ[K] W} (hf : f ≠ 0) :
    ∀ᶠ i in l, f (x i) ≠ 0 :=
  h (LinearMap.ker f) (mt LinearMap.ker_eq_top.mp hf)

/-- Map by a linear transformation, possibly to a space over a
different field, whose range spans. -/
lemma map_span {L : Type} [Field L] [Module L W] [Algebra K L] [IsScalarTower K L W]
    (h : Escapes K x l) {f : V →ₗ[K] W}
    (hf : Submodule.span L (Set.range f) = ⊤) :
    Escapes L (fun i => f (x i)) l := by
  intro U hU
  change ∀ᶠ i in l, x i ∉ (U.restrictScalars K).comap f
  apply h
  intro he
  refine hU (top_unique (hf.ge.trans (Submodule.span_le.mpr ?_)))
  rintro _ ⟨v,rfl⟩
  change v ∈ (U.restrictScalars K).comap f
  rw [he]; trivial

lemma map (h : Escapes K x l) {f : V →ₗ[K] W} (hf : Surjective f) :
    Escapes K (fun i => f (x i)) l :=
  h.map_span (by rw [hf.range_eq, Submodule.span_univ])

lemma avoids (h : Escapes K x l) (S : Finset (Submodule K V)) (hS : ∀ U ∈ S, U ≠ ⊤) :
    ∀ᶠ i in l, ∀ U ∈ S, x i ∉ U :=
  (eventually_all_finset S).mpr fun U hu => h U (hS U hu)

variable {x : X → d → K}

/-- All coordinates eventually nonzero (separately). -/
lemma coord (h : Escapes K x l) (j : d) : ∀ᶠ i in l, x i j ≠ 0 := by
  apply h.eval_ne (f := LinearMap.proj j)
  intro he
  exact one_ne_zero (DFunLike.congr_fun he (fun _ => 1))

end Escapes

variable (K)

/-- Select a subsequence escaping in some subspace. -/
lemma escapes_in_subspace [FiniteDimensional K V] (x : ℕ → V) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (U : Submodule K V) (y : ℕ → U),
      Escapes K y atTop ∧ ∀ i, (y i : V) = x (φ i) := by
  let S := {U : Submodule K V | ∃ᶠ n in atTop, x n ∈ U}
  have : S.Nonempty := ⟨⊤, (Eventually.of_forall (fun _ => trivial)).frequently⟩
  obtain ⟨U,hU,hmin⟩ := wellFounded_lt.has_min S this
  obtain ⟨φ,hφ,hx⟩ := extraction_of_frequently_atTop hU
  refine ⟨φ,hφ,U,fun i => ⟨_,hx i⟩, ?_, fun i => rfl⟩
  intro T hT
  have hlt : T.map U.subtype < U := by
    refine lt_of_le_of_ne ?_ ?_
    · rintro _ ⟨y,_,rfl⟩; exact y.prop
    · intro he
      apply hT
      rw [← Submodule.comap_map_eq_of_injective U.subtype_injective T, he]
      exact top_unique fun y _ => y.prop
  have he : ∀ᶠ n in atTop, x n ∉ T.map U.subtype :=
    not_frequently.mp fun h => hmin _ h hlt
  exact (hφ.tendsto_atTop.eventually he).mono fun i hi hm =>
    hi ⟨⟨_,hx i⟩,hm,rfl⟩

lemma countable_subspaces (V : Type) [AddCommGroup V] [Module K V]
    [Countable K] [FiniteDimensional K V] :
    Countable (Submodule K V) := by
  have : Countable V := (finBasis K V).equivFun.injective.countable
  have hs : Surjective (fun S : Finset V => Submodule.span K (S : Set V)) :=
    fun U => IsNoetherian.noetherian U
  exact hs.countable

/-- Diagonalize failures of finite-union containment over
a countable base field. The parameter n allows varying the bad
set at each stage. -/
lemma exists_escaping_seq [Countable K] [FiniteDimensional K V] (P : ℕ → V → Prop)
    (h : ∀ (n : ℕ) (S : Finset (Submodule K V)), (∀ U ∈ S, U ≠ ⊤) →
      ∃ v, P n v ∧ ∀ U ∈ S, v ∉ U) :
    ∃ x : ℕ → V, Escapes K x atTop ∧ ∀ n, P n (x n) := by
  classical
  have := countable_subspaces K V
  obtain ⟨S,hS⟩ := exists_seq_tendsto (atTop : Filter (Finset (Submodule K V)))
  choose x hx hx' using fun n => h n ((S n).filter (· ≠ ⊤)) (fun _ h => (Finset.mem_filter.mp h).2)
  refine ⟨x,fun U hU => ?_,hx⟩
  filter_upwards [hS.eventually (eventually_ge_atTop {U})] with n hn
  exact hx' n U (Finset.mem_filter.mpr ⟨hn (Finset.mem_singleton_self _),hU⟩)

variable {K} {X : Type} {l : Filter X} {x : X → d → K}

lemma Escapes.ratio (h : Escapes K x l) {a b : d} (hne : a ≠ b) :
    Tendsto (fun i => x i a / x i b) l cofinite := by
  classical
  have hp (c : K) : ∀ᶠ i in l, x i a / x i b ≠ c := by
    let f : (d → K) →ₗ[K] K := LinearMap.proj a - c • LinearMap.proj b
    have hf : f ≠ 0 := by
      intro e
      have := DFunLike.congr_fun e (Pi.single a 1)
      simp [f, Pi.single_eq_of_ne hne.symm] at this
    filter_upwards [h.eval_ne hf, h.coord b] with i hi hb he
    exact hi (sub_eq_zero.mpr ((div_eq_iff hb).mp he))
  intro S hS
  have : ∀ᶠ i in l, ∀ c ∈ Sᶜ, x i a / x i b ≠ c :=
    (eventually_all_finite (show Sᶜ.Finite from hS)).mpr fun c _ => hp c
  exact this.mono fun i hi => by_contra (fun hn => hi _ hn rfl)

/-- Projective height tends to infinity along an escape (dimension ≥ 2). -/
lemma Escapes.tendsto_projHt [NumberField K] [Fintype d] (h : Escapes K x l)
    (hd : 2 ≤ Fintype.card d) : Tendsto (fun i => projHt (x i)) l atTop := by
  obtain ⟨a,b,hne⟩ := Fintype.one_lt_card_iff.mp hd
  have ht := ((northcott_iff_tendsto (Height.logHeight₁ (K := K))).mp inferInstance).comp
    (h.ratio hne)
  simp_rw [projHt_eq_height]
  apply Tendsto.atTop_div_const (by exact_mod_cast Module.finrank_pos)
  refine tendsto_atTop_mono (fun i => ?_) ht
  rw [comp_apply, Height.logHeight₁_div_eq_logHeight]
  rw [show ![x i a,x i b] = x i ∘ ![a,b] by ext j; fin_cases j <;> rfl]
  exact Height.logHeight_comp_le ..

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_QMarks
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Marking places of ℚ by ordinary primes

Statement `IntegerEquivalence`: integer formulation of the joint subspace property.
Includes convenience API for defining things on `qMarks s`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith

attribute [local instance] qMarksPrimeFact

namespace qMarks
variable (s : Finset Nat.Primes)

lemma fin_val (p : s) : (fin p).val = Place.fin (qFinPlace p.val) := rfl

variable {s}

-- Match the instance in JointSubspace specialized to ℚ. It agrees with
-- DivisionRing.toRatAlgebra, but not necessarily at instances transparency.
attribute [local instance 2000] Place.instAlgebraCompletion

variable (E : IntermediateField ℚ ℝ) (D : ∀ p : s, IntermediateField ℚ ℚ_[p.val.val])

lemma coeff_arch : coeff E D (arch s) = E.comap (archEquiv s).toAlgHom := by
  rw [coeff, elim_arch]

lemma coeff_fin (p : s) : coeff E D (fin p) = (D p).comap (finEquiv p).toAlgHom := by
  rw [coeff, elim_fin]

end qMarks

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Integral
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integral boxes from adelic boxes

Proof of the integral box theorem assuming the adelic box
theorem and the equivalence of the integer and projective forms
of the joint property over ℚ. The comparison also works for
tightened or relaxed bounds: negative relaxation of the adelic
system forces integrality, and positive relaxation of that system
admits the integral points of the similarly relaxed box.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Filter Arith Function

/-! ## Transport to an isometrically isomorphic completion -/

namespace Tests
variable {K L L' V : Type} [Field K] [NormedField L] [NormedField L'] [Algebra K L] [Algebra K L']
  [AddCommGroup V] [Module K V]

lemma DefinedOver.transport {E : IntermediateField K L} {A : Tests K L V}
    (h : A.DefinedOver E) (e : L' ≃ₐ[K] L) :
    (A.transport e).DefinedOver (E.comap e.toAlgHom) := by
  intro j x
  change e (e.symm (A.row j x)) ∈ E
  rw [e.apply_symm_apply]
  exact h j x


lemma mag_transport (A : Tests K L V) (e : L' ≃ₐ[K] L) (he : ∀ x, ‖e x‖ = ‖x‖)
    (t : ℝ) (x : V) :
    (A.transport e).mag t x = A.mag t x := by
  rw [mag_iSup, mag_iSup]
  refine iSup_congr fun j => ?_
  change Real.exp (A.wt j * t) * ‖e.symm (A.row j x)‖ = _
  rw [← he, e.apply_symm_apply]

variable [FiniteDimensional K V]

private lemma le_transport {A : Tests K L V} (h : A.Spans) (e : L' ≃ₐ[K] L) :
    A.cost ≤ (A.transport e).cost := by
  obtain ⟨r,hr⟩ := h.exists_optimal
  exact hr.sum_eq.ge.trans (hr.isBasis.transport e).le_cost

lemma Spans.cost_transport {A : Tests K L V} (h : A.Spans) (e : L' ≃ₐ[K] L) :
    (A.transport e).cost = A.cost := by
  have he : (A.transport e).transport e.symm = A := by
    cases A
    unfold Tests.transport
    congr 1
    ext
    exact e.apply_symm_apply _
  exact le_antisymm (by simpa only [he] using le_transport (h.transport e) e.symm)
    (le_transport h e)

end Tests

/-! ## Adelic data attached to an integral box -/

namespace BoxData

attribute [local instance 2000] Place.instAlgebraCompletion

variable {S : Finset Nat.Primes} {d : Type} [Fintype d] (B : BoxData S d)

lemma adelic_arch :
    B.adelic.test (qMarks.arch S) =
      (B.real.append (Tests.coords ℚ ℝ d)).transport (qMarks.archEquiv S) := by
  simp only [adelic, qMarks.elim_arch]

lemma adelic_fin (p : S) :
    B.adelic.test (qMarks.fin p) =
      ((B.padic p).append (Tests.coords ℚ _ d)).transport (qMarks.finEquiv p) := by
  simp only [adelic, qMarks.elim_fin]

lemma cost_adelic : B.adelic.cost = B.cost := by
  funext U
  unfold TestSystem.cost cost
  simp only [Place.rat_weight, one_mul]
  rw [qMarks.sum, adelic_arch]
  congr 1
  · exact (((Tests.coords_spans ..).append_left _).restrict _).cost_transport _
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [adelic_fin]
    exact (((Tests.coords_spans ..).append_left _).restrict _).cost_transport _

lemma DefinedOver.adelic {B : BoxData S d} {E D} (h : B.DefinedOver E D) :
    B.adelic.DefinedOver (qMarks.coeff E D) := by
  refine qMarks.elim ?_ (fun p => ?_)
  · rw [adelic_arch, qMarks.coeff_arch]
    exact (h.1.append (Tests.coords_definedOver _ _ _ _)).transport _
  · rw [adelic_fin, qMarks.coeff_fin]
    exact ((h.2 p).append (Tests.coords_definedOver _ _ _ _)).transport _

private lemma chart_mag {L : Type} [NormedField L] [CharZero L]
    (v : Place ℚ) (T : Tests ℚ L (d → ℚ))
    (e : v.Completion ≃ₐ[ℚ] L) (he : ∀ x, ‖e x‖ = ‖x‖)
    (t : ℝ) (x : d → ℚ) :
    ((T.append (Tests.coords ℚ L d)).transport e).mag t x =
      max (T.mag t x) (supNormAt v x) := by
  rw [Tests.mag_transport _ _ he, Tests.mag_append, Tests.mag_coords]
  congr 1
  refine iSup_congr fun i => ?_
  rw [← e.commutes, he, Place.norm_algebraMap]

lemma mag_arch (t : ℝ) (x : d → ℚ) :
    B.adelic.mag t (qMarks.arch S).val x =
      max (B.real.mag t x) (supNormAt (qMarks.arch S).val x) := by
  rw [TestSystem.mag, dite_eq_left (qMarks.arch S).prop]
  rw [adelic_arch]
  exact chart_mag _ _ _ qMarks.norm_archEquiv _ _

lemma mag_fin (t : ℝ) (p : S) (x : d → ℚ) :
    B.adelic.mag t (qMarks.fin p).val x =
      max ((B.padic p).mag t x) (supNormAt (qMarks.fin p).val x) := by
  rw [TestSystem.mag, dite_eq_left (qMarks.fin p).prop]
  rw [adelic_fin]
  exact chart_mag _ _ _ (qMarks.norm_finEquiv p) _ _

lemma sup_le_mag (t : ℝ) (v : Place ℚ) (x : d → ℚ) :
    supNormAt v x ≤ B.adelic.mag t v x := by
  by_cases hv : v ∈ qMarks S
  · suffices ∀ w : qMarks S, supNormAt w.val x ≤ B.adelic.mag t w.val x from this ⟨_,hv⟩
    exact qMarks.elim (by rw [mag_arch]; exact le_max_right ..)
      (fun p => by rw [mag_fin]; exact le_max_right ..)
  · rw [TestSystem.mag, dite_eq_right hv]

lemma mag_arch_cast (t : ℝ) (x : d → ℤ) :
    B.adelic.mag t (qMarks.arch S).val (cast x) =
      max (B.real.mag t (cast x)) ‖x‖ := by
  rw [mag_arch]
  exact congrArg _ (supNormAt_inf_intCast _ x)

variable {s e H : ℝ}

lemma mem_box_mag (hH : 0 < H) (x : d → ℤ) :
    x ∈ B.box H s e ↔
      B.adelic.mag (Real.log H) (qMarks.arch S).val (cast x) ≤ H ^ (s + e) ∧
      ∀ p, (B.padic p).mag (Real.log H) (cast x) ≤ H ^ e := by
  rw [mag_arch_cast, max_le_iff, and_comm (a := B.real.mag _ _ ≤ _), and_assoc]
  simp only [box, Set.mem_ofPred, Tests.mag_le_rpow hH, add_sub_right_comm s,
    show ∀ w : ℝ, e - w = -w + e from fun _ => by ring]

lemma box_le_adelic (hH : 1 ≤ H) (he : 0 ≤ e) :
    cast '' B.box H s e ⊆ B.adelic.box H s e := by
  classical
  rintro _ ⟨x,hx,rfl⟩ v
  rw [mem_box_mag _ (zero_lt_one.trans_le hH)] at hx
  by_cases hv : v ∈ qMarks S
  · rw [ite_eq_left hv]
    suffices ∀ w : qMarks S,
        B.adelic.mag (Real.log H) w.val (cast x) ≤ if w.val.IsInf then H ^ (s+e) else H ^ e
      from this ⟨_,hv⟩
    refine qMarks.elim ?_ (fun p => ?_)
    · rw [ite_eq_left (show (qMarks.arch S).val.IsInf from rfl)]
      exact hx.1
    · have hn : ¬(qMarks.fin p).val.IsInf := Place.not_isInf_fin _
      rw [ite_eq_right hn, mag_fin]
      exact max_le (hx.2 p) ((supNormAt_intCast_le_one _ hn _).trans (Real.one_le_rpow hH he))
  · have hn := mt ((qMarks S).mem_of_isInf (v := v)) hv
    rw [ite_eq_right hn, ite_eq_right hv, TestSystem.mag, dite_eq_right hv]
    exact supNormAt_intCast_le_one _ hn _

lemma adelic_le_box (hH : 1 ≤ H) (he : e ≤ 0) :
    B.adelic.box H s e ⊆ cast '' B.box H s e := by
  intro x hx
  have hi (i : d) : IsIntegral ℤ (x i) := by
    rw [FinPlace.isIntegral_iff]
    intro v
    apply (le_supNormAt (.fin v) x i).trans
    refine le_trans ((B.sup_le_mag ..).trans (hx (.fin v))) ?_
    rw [ite_eq_right (Place.not_isInf_fin _)]
    split
    · exact Real.rpow_le_one_of_one_le_of_nonpos hH he
    · exact le_rfl
  choose z hz using fun i => IsIntegrallyClosed.isIntegral_iff.mp (hi i)
  have hzx : cast z = x := funext fun i => by simpa [cast] using hz i
  refine ⟨z, ?_, hzx⟩
  rw [mem_box_mag _ (zero_lt_one.trans_le hH), hzx]
  constructor
  · have hm := hx (qMarks.arch S).val
    rwa [ite_eq_left (show (qMarks.arch S).val.IsInf from rfl)] at hm
  · intro p
    have hn : ¬(qMarks.fin p).val.IsInf := Place.not_isInf_fin _
    have hm := hx (qMarks.fin p).val
    rw [ite_eq_right hn, ite_eq_left (qMarks.fin p).prop, mag_fin] at hm
    exact (le_max_left ..).trans hm

/-! ## Transfer the conclusions -/

variable {γ : ℕ → ℝ}

lemma face_of_adelic {W} (h : B.adelic.FaceConclusions γ s W) :
    HasBoxFace cast B.box 1 B.cost γ s W := by
  have hf : HasBoxFace id B.adelic.box 1 B.cost γ s W := by
    simpa [cost_adelic] using h.boxFace
  refine ⟨hf.toHasFace, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ,hδ,hc⟩ := hf.count ε hε
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hc,eventually_ge_atTop 1] with H hcH hH T hsub hsup
    obtain ⟨hfin,hbound⟩ := hcH (cast '' T)
      ((B.adelic_le_box hH (neg_nonpos.mpr hδ.le)).trans (Set.image_mono hsub))
      ((Set.image_mono hsup).trans (B.box_le_adelic hH hδ.le))
    rw [Set.ncard_image_of_injective _ cast_injective] at hbound
    exact ⟨hfin.of_finite_image cast_injective.injOn, hbound⟩
  · obtain ⟨δ,hδ,hu⟩ := hf.upper
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hu,eventually_ge_atTop 1] with H huH hH
    rw [Set.image_id] at huH
    exact (Submodule.span_mono (B.box_le_adelic hH hδ.le)).trans huH
  · intro r hr
    obtain ⟨δ,hδ,hl⟩ := hf.lower r hr
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hl,eventually_ge_atTop 1] with H hlH hH
    rw [Set.image_id] at hlH
    exact hlH.trans (Submodule.span_mono (B.adelic_le_box hH (neg_nonpos.mpr hδ.le)))

lemma minima_of_adelic (h : HasBoxMinima id B.adelic.box γ) :
    HasBoxMinima cast B.box γ where
  past i hi ε hε := by
    obtain ⟨δ,hδ,hp⟩ := h.past i hi ε hε
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hp,eventually_ge_atTop 1] with H hpH hH
    rw [Set.image_id, Set.image_id] at hpH
    exact ⟨hpH.1.trans_le (Submodule.finrank_mono (Submodule.span_mono
        (B.adelic_le_box hH (neg_nonpos.mpr hδ.le)))),
      (Submodule.finrank_mono (Submodule.span_mono (B.box_le_adelic hH hδ.le))).trans hpH.2⟩

lemma conclusions_of_adelic (hp : B.adelic.PolygonConclusions γ)
    (hf : ∀ s, ∃ W, B.adelic.FaceConclusions γ s W)
    (hm : HasBoxMinima id B.adelic.box γ) :
    B.Conclusions := by
  have hp' := hp.toIsLowerPolygon
  rw [cost_adelic] at hp'
  constructor
  · exact ⟨γ, hp', (fun s => (hf s).imp fun _ => B.face_of_adelic), B.minima_of_adelic hm⟩
  · intro s hs
    obtain ⟨W,hW⟩ := hf s
    have h := B.face_of_adelic hW
    have he : W = ⊥ := by
      by_contra hne
      have hn : 0 ≤ score B.cost s W := by
        simpa [score, cost_bot] using h.le ⊥
      exact (hs W hne).not_ge (sub_nonneg.mp hn)
    subst W
    obtain ⟨δ,hδ,hu⟩ := h.upper
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hu,eventually_ge_atTop 0] with H huH hH
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (B.zero_mem hH _ _))
    intro x hx
    have hz : cast x = 0 :=
      (Submodule.mem_bot _).mp (huH (Submodule.subset_span ⟨x,hx,rfl⟩))
    exact Set.mem_singleton_iff.mpr (cast_injective (hz.trans cast_zero.symm))

end BoxData

theorem IntegralBoxTheorem.assemblyStep :
    AdelicBoxTheorem → IntegerEquivalence → IntegralBoxTheorem := by
  intro had hie S E D iq d _ B hB
  obtain ⟨_,_,hp,hf,hm⟩ := had ((hie S E D).mp iq) B.adelic hB.adelic
  exact B.conclusions_of_adelic hp hf hm

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Joint
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From products to bounds for generic points

Equivalence of the joint subspace property and the generic bounds.
Also a semistable failure witness for use upstream.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

variable [Fintype d] [Fintype e] {E : LocalCoeff S}

omit [NumberField K] in
lemma card_pos_of_vector {x : d → K} (hx : x ≠ 0) : 0 < Fintype.card d := by
  by_contra! hc
  exact hx (funext fun i => False.elim (hc.not_gt (Fintype.card_pos_iff.mpr ⟨i⟩)))

namespace BasisSystem
variable (B : BasisSystem S d)

lemma eventually_regular {X : Type} {l : Filter X} {x : X → d → K}
    (hx : ∀ᶠ n in l, x n ≠ 0) (h : Escapes K x l) :
    ∀ᶠ n in l, B.Regular (x n) := by
  refine hx.and (eventually_all.mpr fun v => eventually_all.mpr fun i => h.eval_ne ?_)
  have hli : LinearIndependent v.val.Completion (B.toTest.test v).row := by
    rw [← Tests.matrix_li_iff]
    change LinearIndependent _ (Tests.ofMatrix K _ _).matrix.row
    rw [Tests.matrix_ofMatrix]
    exact B.li v
  exact hli.ne_zero i


variable {B} {x : d → K}

lemma testProduct_eq (hx : B.Regular x) :
    testProduct B.matrix x = exp (-B.total x) := by
  rw [testProduct, total, Fintype.sum_prod_type, ← Finset.sum_neg_distrib, exp_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← Finset.sum_neg_distrib, exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hr : (B.toTest.test v).row i x =
      (B.matrix v).mulVec (fun j => algebraMap K _ (x j)) i :=
    Tests.ofMatrix_apply _ _ _ _
  have hp := norm_pos_iff.mpr (hx.2 v i)
  have hs := supNormAt_pos v.val hx.1
  rw [← hr, rpow_def_of_pos (div_pos hp hs), log_div hp.ne' hs.ne',
    penalty, ← mul_neg, neg_sub, mul_comm]

lemma penalty_smul (hx : B.Regular x) {a : K} (ha : a ≠ 0) :
    B.penalty (a • x) = B.penalty x := by
  funext j
  have hne : j.1.val.abv a ≠ 0 := by simpa using ha
  rw [penalty, penalty, supNormAt_smul, log_mul hne (supNormAt_pos _ hx.1).ne',
    map_smul, Algebra.smul_def, norm_mul, Place.norm_algebraMap,
    log_mul hne (norm_ne_zero_iff.mpr (hx.2 _ _)), add_sub_add_left_eq_sub]
lemma total_dim_one (hd : ¬ 2 ≤ Fintype.card d) (hx : B.Regular x)
    {y} (hy : y ≠ 0) : B.total y = B.total x := by
  have hpos := card_pos_of_vector hx.1
  have hdim : finrank K (d → K) = 1 := by rw [finrank_fintype_fun_eq_card]; omega
  obtain ⟨a,rfl⟩ := exists_smul_eq_of_finrank_eq_one hdim hx.1 y
  have ha : a ≠ 0 := by rintro rfl; exact hy (zero_smul ..)
  rw [total, total, penalty_smul hx ha]

lemma total_le (h : JointSubspace S E) (hB : B.toTest.DefinedOver E)
    {X : Type} {l : Filter X} [l.NeBot] {x : X → d → K}
    (hx : ∀ᶠ n in l, x n ≠ 0) (hesc : Escapes K x l) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ n in l, B.total (x n) ≤
      (Fintype.card d + ε) * projHt (x n) + C := by
  have hr := B.eventually_regular hx hesc
  by_cases hd : 2 ≤ Fintype.card d
  · obtain ⟨u,hu,hh⟩ := h d hd B.matrix B.li (B.definedOver_iff.mp hB) ε hε
    refine ⟨0,?_⟩
    filter_upwards [hr, hesc.avoids u hu] with n hr hn
    rw [add_zero]
    by_contra! hc
    obtain ⟨W,hW,hw⟩ := hh (x n) hr.1
      (by rw [testProduct_eq hr, neg_mul, exp_lt_exp, neg_lt_neg_iff]; exact hc)
    exact hn W hW hw
  · obtain ⟨i,hi⟩ := hr.exists
    refine ⟨B.total (x i),?_⟩
    filter_upwards [hx] with n hn
    rw [total_dim_one hd hi hn]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (projHt_nonneg _))

variable (B)

lemma penalty_bdd : ∃ C : ℝ, ∀ x, B.Regular x → ∀ j, -C ≤ B.penalty x j := by
  choose c hc using fun j : S × d =>
    (Tests.coords_spans K j.1.val.Completion d).bound 0 ((B.toTest.test j.1).row j.2)
  obtain ⟨C,hC⟩ := (Set.finite_range fun j => j.1.val.weight * c j).bddAbove
  refine ⟨C,fun x hx j => le_trans (neg_le_neg (hC ⟨j,rfl⟩)) ?_⟩
  have hs := supNormAt_pos j.1.val hx.1
  have h := hc j x
  simp_rw [Tests.mag_coords, Place.norm_algebraMap] at h
  have hl := log_le_log (norm_pos_iff.mpr (hx.2 _ _))
    (show _ ≤ exp (c j) * supNormAt j.1.val x from h)
  rw [log_mul (exp_ne_zero _) hs.ne', log_exp] at hl
  rw [penalty, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith) j.1.val.weight_pos.le

variable {B}

/-- Max-norm dictionary: scaled weight bounded by penalty up to
a local loss L iff that loss covers weighted log norm change. -/
lemma penalty_loc (hx : B.Regular x) (t : ℝ) (v : S) (L : ℝ) :
    (∀ i, v.val.weight * B.wt v i * t ≤ B.penalty x (v,i) + v.val.weight * L) ↔
      log ((B.toTest.test v).mag t x) - log (supNormAt v.val x) ≤ L := by
  rw [sub_le_iff_le_add,
    log_le_iff_le_exp ((B.toTest.spans v).mag_pos t hx.1), Tests.mag_le_exp]
  refine forall_congr' fun (i : d) => ?_
  change
    (v.val.weight * (B.toTest.test v).wt i * t ≤
      v.val.weight * (log (supNormAt v.val x) - log ‖(B.toTest.test v).row i x‖) +
        v.val.weight * L) ↔ _
  rw [mul_assoc, ← mul_add, mul_le_mul_iff_right₀ v.val.weight_pos,
    ← log_le_iff_le_exp (norm_pos_iff.mpr (hx.2 v i))]
  constructor <;> intro h <;> linarith

lemma cost_j : B.toTest.cost ⊤ = ∑ j : S × d, j.1.val.weight * B.wt j.1 j.2 := by
  rw [B.cost, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]

lemma cost_le_total (hx : B.Regular x) (t : ℝ) :
    B.toTest.cost ⊤ * t ≤ B.total x + Fintype.card d * (B.toTest.ht t x - projHt x) := by
  rw [B.cost, Finset.sum_mul, total, Fintype.sum_prod_type,
    TestSystem.ht_sub_projHt, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (penalty_loc hx t v _).mpr le_rfl i

lemma ht_le_proj (hx : B.Regular x) (t : ℝ)
    (h : ∀ j : S × d, j.1.val.weight * B.wt j.1 j.2 * t ≤ B.penalty x j) :
    B.toTest.ht t x ≤ projHt x := by
  rw [← sub_nonpos, TestSystem.ht_sub_projHt]
  refine Finset.sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos v.val.weight_pos.le ?_
  exact (penalty_loc hx t v 0).mp (fun i => by rw [mul_zero, add_zero]; exact h (v,i))

/-! ## Joint implies generic -/

lemma generic (h : JointSubspace S E) (hB : B.toTest.DefinedOver E) :
    B.toTest.Generic := by
  intro t ht x hx hesc s hs
  obtain ⟨i,hi⟩ := hx.exists
  have hd : (0:ℝ) < Fintype.card d := by exact_mod_cast card_pos_of_vector hi
  rw [lt_div_iff₀' hd] at hs
  obtain ⟨D,_,hD⟩ := B.toTest.ht_compare_linear
  obtain ⟨ε,hε,hgap⟩ : ∃ ε : ℝ, 0 < ε ∧
      Fintype.card d * s + ε * (s + D) < B.toTest.cost ⊤ := by
    have ht' : Tendsto (fun z => Fintype.card d * s + z * (s + D)) (𝓝[>] 0)
        (𝓝 (Fintype.card d * s)) := by
      have hc : Continuous (fun z => Fintype.card d * s + z * (s + D)) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0) |>.tendsto
    exact (eventually_mem_nhdsWithin.and (ht'.eventually (gt_mem_nhds hs))).exists
  obtain ⟨C,hC⟩ := total_le h hB hx hesc ε hε
  filter_upwards [ht.eventually (eventually_ge_atTop 1), B.eventually_regular hx hesc,
    hC, ht.eventually (eventually_add_lt_slope hgap C)] with n ht' hr hC hlt
  rw [le_div_iff₀ (zero_lt_one.trans_le ht')]
  by_contra! hc
  have hproj := (abs_sub_le_iff.mp (hD _ ht' (x n))).2
  have hps : projHt (x n) ≤ (s + D) * t n := by rw [add_mul]; linarith
  linarith only [hlt, hC, cost_le_total hr (t n),
    mul_le_mul_of_nonneg_left hps hε.le, mul_le_mul_of_nonneg_left hc.le hd.le]

/-! ## Generic implies joint -/

/-- Given vectors of gains bounded below, with total tending to infinity,
we can fix lower bounds for the relative gains, summing to nearly one,
holding on a subsequence. -/
private lemma shares {J : Type} [Fintype J] (p : ℕ → J → ℝ)
    (t : ℕ → ℝ) (hsum : ∀ n, ∑ j, p n j = t n) (ht : Tendsto t atTop atTop)
    (C : ℝ) (h : ∀ᶠ n in atTop, ∀ j, -C ≤ p n j)
    {r : ℝ} (hr : r < 1) :
    ∃ a : J → ℝ, r < ∑ j, a j ∧ ∃ᶠ n in atTop, ∀ j, a j * t n ≤ p n j := by
  let f (n : ℕ) (j : J) := p n j / t n
  have hf (n) (hn : 0 < t n) : ∑ j, f n j = 1 := by
    simp_rw [f, ← Finset.sum_div, hsum, div_self hn.ne']
  have hbox : ∀ᶠ n in atTop, f n ∈
      Set.Icc (fun _ => -1) (fun _ => (Fintype.card J:ℝ)) := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      ht.eventually (eventually_ge_atTop C), h] with n hp hc h
    have hl (j) : -1 ≤ f n j := by
      unfold f
      rw [le_div_iff₀ hp, neg_one_mul]
      exact (neg_le_neg hc).trans (h j)
    refine ⟨hl,fun j => ?_⟩
    have hj := Finset.single_le_sum (f := fun i => 1 + f n i)
      (fun i _ => by linarith [hl i]) (Finset.mem_univ j)
    rw [Finset.sum_add_distrib, hf n hp, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at hj
    linarith
  obtain ⟨a,_,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq' hbox.frequently
  have e : ∑ j, a j = 1 := by
    refine tendsto_nhds_unique (tendsto_finsetSum _ (fun j _ => tendsto_pi_nhds.mp ha j))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [(ht.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop 0)] with n hn
    exact (hf (φ n) hn).symm
  have hl : Tendsto (fun δ => ∑ j, (a j - δ)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun δ => ∑ j, (a j - δ)) := by fun_prop
    simpa only [sub_zero, e] using
      ((hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)).tendsto
  obtain ⟨δ,hδ,hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ r < ∑ j, (a j - δ) :=
    (eventually_mem_nhdsWithin.and (hl.eventually (lt_mem_nhds hr))).exists
  refine ⟨fun j => a j - δ,hδ', hφ.tendsto_atTop.frequently
    (Eventually.frequently (eventually_all.mpr (fun j => ?_)))⟩
  filter_upwards [(tendsto_pi_nhds.mp ha j).eventually (lt_mem_nhds (sub_lt_self _ hδ)),
    (ht.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop 0)] with n hn ht'
  exact (le_div_iff₀ ht').mp hn.le

lemma no_escaping_violations (gen : AllGeneric E) (hB : B.toTest.DefinedOver E)
    (hd : 2 ≤ Fintype.card d) (ε : ℝ) (hε : 0 < ε) {x : ℕ → d → K}
    (hx : ∀ᶠ n in atTop, x n ≠ 0) (hesc : Escapes K x atTop)
    (hv : ∀ n, testProduct B.matrix (x n) <
      exp ((-(Fintype.card d + ε)) * projHt (x n))) : False := by
  let t n := B.total (x n)
  have hr := B.eventually_regular hx hesc
  have hl : ∀ᶠ n in atTop, (Fintype.card d + ε) * projHt (x n) < t n := by
    filter_upwards [hr] with n hn
    specialize hv n
    rwa [testProduct_eq hn, neg_mul, exp_lt_exp, neg_lt_neg_iff] at hv
  have hd' : (0:ℝ) < Fintype.card d := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hd
  have hp := add_pos hd' hε
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_mono' _ (hl.mono (fun _ hh => hh.le))
      ((hesc.tendsto_projHt hd).const_mul_atTop hp)
  obtain ⟨C,hC⟩ := B.penalty_bdd
  obtain ⟨a,ha,hf⟩ := shares (fun n => B.penalty (x n)) t (fun _ => rfl) ht C
    (hr.mono fun _ hn => hC _ hn) ((div_lt_one hp).mpr (lt_add_of_pos_right _ hε))
  let B' := {B with wt := fun v i => a (v,i) / v.val.weight}
  have hw (j : S × d) : j.1.val.weight * B'.wt j.1 j.2 = a j :=
    mul_div_cancel₀ _ j.1.val.weight_pos.ne'
  have hs : 1 / (Fintype.card d + ε) < B'.toTest.cost ⊤ / Fintype.card d := by
    rw [lt_div_iff₀' hd', ← mul_div_assoc, mul_one, cost_j]
    simpa only [hw] using ha
  have hg := gen d B'.toTest (show B'.toTest.DefinedOver E from hB) t ht x hx hesc _ hs
  obtain ⟨n,hf,hg,hr,hl,hn⟩ :=
    (hf.and_eventually (hg.and (hr.and (hl.and (ht.eventually (eventually_gt_atTop 0)))))).exists
  rw [le_div_iff₀' hn, ← mul_div_assoc, mul_one] at hg
  have hu : B'.toTest.ht (t n) (x n) ≤ projHt (x n) := by
    refine ht_le_proj (B := B') hr (t n) (fun j => ?_)
    rw [hw]
    exact hf j
  exact hl.not_ge ((div_le_iff₀' hp).mp (hg.trans hu))
end BasisSystem

lemma AllGeneric.joint (gen : AllGeneric E) : JointSubspace S E := by
  intro d _ hd M hM hE ε hε
  by_contra! hc
  have : Countable K := (finBasis ℚ K).equivFun.injective.countable
  obtain ⟨x,hesc,hx⟩ := exists_escaping_seq K (fun _ x => x ≠ 0 ∧
    testProduct M x < exp ((-(Fintype.card d + ε)) * projHt x))
    (fun _ u hu => by
      obtain ⟨x,hx0,hv,ha⟩ := hc u hu
      exact ⟨x,⟨hx0,hv⟩,ha⟩)
  let B : BasisSystem S d := ⟨M, fun _ _ => 0, hM⟩
  exact BasisSystem.no_escaping_violations gen (B.definedOver_iff.mpr hE) hd ε hε
    (Eventually.of_forall (fun n => (hx n).1)) hesc (fun n => (hx n).2)

/-! ## Transfer and descent -/

namespace TestSystem
variable {A : TestSystem S d} {B : TestSystem S e}

lemma Generic.of_map {f : (d → K) →ₗ[K] (e → K)} (h : B.Generic)
    (hf : A.Pulls B f) (hsurj : Function.Surjective f)
    (hne : f ≠ 0 ∨ Function.Injective f) (hav : A.average ≤ B.average) :
    A.Generic := by
  intro t ht x hx hesc s hs
  have hfne : ∀ᶠ n in atTop, f (x n) ≠ 0 := by
    rcases hne with hne|hinj
    · exact hesc.eval_ne hne
    · exact hx.mono fun _ hn he => hn (hinj (he.trans (map_zero f).symm))
  obtain ⟨a,hsa,ha⟩ := exists_between ((show s < A.average from hs).trans_le hav)
  obtain ⟨C,hC⟩ := hf.ht_le
  have hg := h t ht _ hfne (hesc.map hsurj) a ha
  filter_upwards [hfne, hg, ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_add_lt_slope hsa C)] with n hfne hn hp hlt
  rw [le_div_iff₀ hp] at hn ⊢
  exact le_of_add_le_add_right ((hlt.le.trans hn).trans (hC _ hp.le _ hfne))

lemma Generic.of_equiv {A' : TestSystem S d} (h : A'.Generic)
    (hf : A.Pulls A' LinearMap.id) (hg : A'.Pulls A LinearMap.id) :
    A.Generic :=
  h.of_map hf Function.surjective_id (.inr Function.injective_id)
    (by unfold average; rw [hf.cost_eq hg])

lemma failure_sequence (h : ¬ A.Generic) :
    ∃ (t : ℕ → ℝ) (x : ℕ → d → K) (s : ℝ), s < A.average ∧
      Tendsto t atTop atTop ∧ Escapes K x atTop ∧
      (∀ n, x n ≠ 0) ∧ (∀ n, A.ht (t n) (x n) ≤ s * t n) := by
  unfold Generic at h
  simp only [not_forall, not_eventually] at h
  obtain ⟨t,ht,x,hx,hesc,s,hs,hf⟩ := h
  obtain ⟨φ,hφ,hh⟩ := extraction_of_frequently_atTop (hf.and_eventually
    (hx.and (ht.eventually (eventually_gt_atTop 0))))
  exact ⟨_, _, s, hs, ht.comp hφ.tendsto_atTop, hesc.comp hφ.tendsto_atTop,
    fun n => (hh n).2.1, fun n => ((div_lt_iff₀ (hh n).2.2).mp (not_le.mp (hh n).1)).le⟩
lemma descent (hA : A.DefinedOver E) (h : ¬ A.Generic) (hns : ¬ A.Semistable) :
    ∃ (e : Type) (_ : Fintype e) (B : TestSystem S e),
      Fintype.card e < Fintype.card d ∧ B.DefinedOver E ∧ ¬ B.Generic := by
  obtain ⟨_,_,_,_,_,_,hx,_⟩ := failure_sequence h
  have hd := card_pos_of_vector (hx 0)
  have hd' : (Fintype.card d : ℝ) ≠ 0 := by positivity
  have he : A.average * Fintype.card d = A.cost ⊤ := div_mul_cancel₀ _ hd'
  obtain ⟨U,hU⟩ := not_forall.mp hns
  have hbot : U ≠ ⊥ := by rintro rfl; simp [cost_bot] at hU
  have htop : U ≠ ⊤ := by
    rintro rfl
    rw [finrank_top, finrank_fintype_fun_eq_card, he] at hU
    exact hU le_rfl
  let b := (finBasis K ((d → K) ⧸ U)).equivFun
  let f := b.toLinearMap.comp U.mkQ
  have hk : LinearMap.ker f = U := by
    unfold f
    rw [LinearMap.ker_comp_of_ker_eq_bot _ b.ker, Submodule.ker_mkQ]
  have hf : Function.Surjective f := b.surjective.comp U.mkQ_surjective
  have hne : f ≠ 0 := by
    intro he
    apply htop
    rw [← hk, he, LinearMap.ker_zero]
  obtain ⟨B,hB,hp,hcost⟩ := exists_quotient hA hf
  rw [hk] at hcost
  have heq := U.finrank_quotient_add_finrank
  have hlt := Submodule.finrank_lt htop
  rw [finrank_fintype_fun_eq_card] at heq hlt
  have hupos : 0 < finrank K U := by
    simpa using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hbot)
  refine ⟨_,_,B,by rw [Fintype.card_fin]; omega,hB,fun hg =>
    h (hg.of_map hp hf (.inl hne) ?_)⟩
  have hqpos : (0:ℝ) < finrank K ((d → K) ⧸ U) := by exact_mod_cast (show 0 < _ by omega)
  rw [show B.average = B.cost ⊤ / _ from rfl, Fintype.card_fin, le_div_iff₀ hqpos]
  rw [← heq, Nat.cast_add, mul_add] at he
  linarith only [he, hcost, hU]

end TestSystem

lemma JointSubspace.allGeneric (h : JointSubspace S E) : AllGeneric E := by
  intro d _ A hA
  obtain ⟨B,hf,hg,hB⟩ := A.exists_basis
  exact (BasisSystem.generic h (hB E hA)).of_equiv hf hg
lemma semistable_witness (E : LocalCoeff S) (h : ¬ JointSubspace S E) :
    ∃ (d : Type) (_ : Fintype d) (B : BasisSystem S d)
      (t : ℕ → ℝ) (x : ℕ → d → K) (s₀ s : ℝ),
      B.toTest.DefinedOver E ∧ s₀ < s ∧
      (∀ U : Submodule K (d → K), s * (finrank K U : ℝ) ≤ B.toTest.cost U) ∧
      Tendsto t atTop atTop ∧ Escapes K x atTop ∧
      (∀ n, x n ≠ 0) ∧ (∀ n, B.toTest.ht (t n) (x n) ≤ s₀ * t n) := by
  let Bad (n : ℕ) := ∃ (d : Type) (_ : Fintype d) (A : TestSystem S d),
    Fintype.card d = n ∧ A.DefinedOver E ∧ ¬ A.Generic
  have hex : ∃ n, Bad n := by
    by_contra! hc
    apply h
    refine AllGeneric.joint (fun d inst A hA => ?_)
    exact of_not_not (fun hn => hc _ ⟨d,inst,A,rfl,hA,hn⟩)
  obtain ⟨d,inst,A,hnd,hA,hAn⟩ := Nat.find_spec hex
  obtain ⟨B,hf,hg,hB⟩ := A.exists_basis
  specialize hB E hA
  have hBn : ¬ B.toTest.Generic := fun hgen => hAn (hgen.of_equiv hf hg)
  have hss : B.toTest.Semistable := by
    by_contra hc
    obtain ⟨e,inst',C,hlt,hC⟩ := TestSystem.descent hB hBn hc
    rw [hnd] at hlt
    exact Nat.find_min hex hlt ⟨e,inst',C,rfl,hC⟩
  obtain ⟨t,x,s,hs,hseq⟩ := TestSystem.failure_sequence hBn
  exact ⟨d,inst,B,t,x,s,B.toTest.average,hB,hs,hss,hseq⟩

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Wedge
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exterior coordinates for moving minima

For a square system the compound measures exterior coordinates.
Using only the determinant triangle bound, the sum of minima, and
an exchange of one basis vector, we get height estimates in both
directions for exterior coordinates in a minimum basis, to bounded error.

This lets us prove convergence from generic bounds: first for the
first minimum, then by exterior powers for all minima.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

open Gauge
open Set (powersetCard)

lemma compound_abv_le {L : Type} [Field L] [Algebra K L] {v : Place K}
    {α : AbsoluteValue L ℝ} (hα : IsSeminorm v α) (M : Matrix d e L)
    (r : d → ℝ) (c : e → ℝ) (h : ∀ i j, α (M i j) ≤ exp (r i + c j))
    (k : ℕ) (I : powersetCard d k) (J : powersetCard e k) :
    α (M.compound k I J) ≤ exp ((∑ i ∈ I.val, r i) +
      (∑ j ∈ J.val, c j) + k * arch v (log k)) := by
  rw [Matrix.compound_apply]
  have h' := abv_det_le hα (M.submatrix (enumSub I) (enumSub J))
    (fun i => r (enumSub I i)) (fun j => c (enumSub J j)) (fun i j => h ..)
  rwa [sum_enumSub, sum_enumSub, Fintype.card_fin] at h'

variable [Fintype d]

namespace BasisSystem
variable (B : BasisSystem S d)


lemma evalMat_apply (v : S) (b : Basis d K (d → K)) (i j : d) :
    B.evalMat v b i j = (B.toTest.test v).row i (b j) :=
  (Tests.ofMatrix_apply (B.matrix v) (B.wt v) i (b j)).symm

lemma mag_eval (v : S) (b : Basis d K (d → K)) (t : ℝ) (j : d) (c : ℝ) :
    B.toTest.mag t v.val (b j) ≤ exp c ↔
      ∀ i, ‖B.evalMat v b i j‖ ≤ exp (-(B.wt v i * t) + c) := by
  rw [TestSystem.mag_marked, Tests.mag_le_exp]
  refine forall_congr' fun (i : d) => ?_
  rw [evalMat_apply, neg_add_eq_sub]
  rfl

lemma evalMat_compound (k : ℕ) (v : S) (b : Basis d K (d → K)) :
    (B.compound k).evalMat v (compoundBasis k b) = (B.evalMat v b).compound k := by
  rw [evalMat, evalMat, matrix_compound, basisMat_compoundBasis,
    Matrix.compound_mul, Matrix.compound_map]

lemma mag_compound (k : ℕ) (t : ℝ) (v : Place K) (b : Basis d K (d → K))
    (c : d → ℝ) (hc : ∀ j, B.toTest.mag t v (b j) ≤ exp (c j)) (J : powersetCard d k) :
    (B.compound k).toTest.mag t v (compoundBasis k b J) ≤
      exp ((∑ j ∈ J.val, c j) + k * arch v (log k)) := by
  by_cases hv : v ∈ S
  · lift v to S using hv
    rw [mag_eval, evalMat_compound]
    intro I
    rw [wt_compound, Finset.sum_mul, ← Finset.sum_neg_distrib, ← add_assoc]
    exact compound_abv_le (α := NormedField.toAbsoluteValue _)
      (isSeminorm_completion v.val) (B.evalMat v b) (fun i => -(B.wt v i * t)) c
      (fun i j => (B.mag_eval ..).mp (hc j) i) k I J
  · simp_rw [TestSystem.mag_unmarked _ _ hv] at hc ⊢
    rw [compoundBasis_apply]
    refine Gauge.sup_le (v := v) (exp_pos _).le fun I => ?_
    have h := compound_abv_le (isSeminorm_abv v) (basisMat b) (fun _ => 0) c
      (fun i j => by rw [zero_add]; exact (le_supNormAt v (b j) i).trans (hc j)) k I J
    rw [Finset.sum_const_zero, zero_add] at h
    exact h
lemma ht_compound (k : ℕ) (t : ℝ) (b : Basis d K (d → K)) (J : powersetCard d k) :
    (B.compound k).toTest.ht t (compoundBasis k b J) ≤
      (∑ j ∈ J.val, B.toTest.ht t (b j)) + k * log k := by
  refine ((B.compound k).toTest.hasMean_ht t _).le
    ((hasMean_sum (s := J.val) (fun j _ => B.toTest.hasMean_ht t (b j))).add
      ((hasMean_arch _).const_mul _)) fun v => ?_
  refine (log_le_iff_le_exp ((B.compound k).toTest.mag_pos t v
    ((compoundBasis k b).ne_zero J))).mpr ?_
  exact B.mag_compound k t v b _
    (fun j => (exp_log (B.toTest.mag_pos t v (b.ne_zero j))).ge) J

end BasisSystem

open Finset (univ)

lemma TestSystem.lower_basis (A : TestSystem S d) (t : ℝ) (b : Basis d K (d → K))
    (g : d → ℝ) (h : ∀ i, A.ht t (b i) ≤ g i) (C : ℝ)
    (hs : ∑ i, g i ≤ Gauge.cost (A.mag t) + C)
    (i : d) (x : d → K) (hx : b.repr x i ≠ 0) :
    g i - C ≤ A.ht t x := by
  rw [← det_update] at hx
  obtain ⟨b',hb⟩ := exists_basis_det b hx
  have hcost : Gauge.cost (A.mag t) ≤ ∑ j, A.ht t (b' j) :=
    (A.good t).cost_le_sum_height b'
  have h' : ∑ j ∈ univ.erase i, A.ht t (b' j) ≤ ∑ j ∈ univ.erase i, g j := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [hb, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    exact h j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs hcost
  have hi : b' i = x := by rw [hb, Function.update_self]
  rw [hi] at hcost
  linarith only [hs, hcost, h']

namespace BasisSystem

variable [MinkowskiLaws.{0,0}] (B : BasisSystem S d) (k : ℕ)

/-- The total of the k-th exterior profile data, with multiplicity,
tracks gauge cost. -/
lemma sum_mu_le_cost :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ e : d ≃ Fin (Fintype.card d),
      ∑ I : powersetCard d k, ∑ i ∈ I.val, B.toTest.minimum t (e i) ≤
        Gauge.cost ((B.compound k).toTest.mag t) + C := by
  obtain ⟨C,hC⟩ := B.toTest.minsum
  obtain ⟨D,hD⟩ := (B.compound k).toTest.gauge_cost
  refine ⟨D + incidenceCard (Fintype.card d) k * C, fun t ht e => ?_⟩
  rw [sum_sum_powersetCard k (fun i => B.toTest.minimum t (e i)),
    e.sum_comp (fun i => B.toTest.minimum t i.val), ← ordinate_eq_fin]
  have h1 := (abs_sub_le_iff.mp (hC t ht)).1
  have h2 := (abs_sub_le_iff.mp (hD t ht)).2
  rw [sub_le_iff_le_add'] at h1 h2
  apply (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (incidenceCard _ k))).trans
  rw [mul_add, ← mul_assoc, ← cost_compound, ← add_assoc]
  exact add_le_add h2 le_rfl

lemma wedge :
    ∃ C, ∀ t : ℝ, 0 ≤ t → ∀ e b, B.toTest.Minimizes t e b → B.WedgeBounds k C t e b := by
  obtain ⟨D,hD⟩ := B.sum_mu_le_cost k
  let c : ℝ := k * log k
  let E := D + Fintype.card (powersetCard d k) * c
  refine ⟨max c (E-c), fun t ht e b hb => ?_⟩
  let g (I : powersetCard d k) := (∑ i ∈ I.val, B.toTest.minimum t (e i)) + c
  have h (I) : (B.compound k).toTest.ht t (compoundBasis k b I) ≤ g I := by
    unfold g c
    unfold TestSystem.Minimizes at hb
    simp_rw [← hb]
    exact B.ht_compound k t b I
  have hs : ∑ I, g I ≤ Gauge.cost ((B.compound k).toTest.mag t) + E := by
    unfold g E
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← add_assoc]
    exact add_le_add (hD t ht e) le_rfl
  refine ⟨fun I => (h I).trans (add_le_add le_rfl (le_max_left ..)), fun I x hx => ?_⟩
  refine le_trans ?_ ((B.compound k).toTest.lower_basis t _ g h E hs I x hx)
  unfold g
  rw [← sub_sub_eq_add_sub _ E c]
  exact sub_le_sub le_rfl (le_max_right ..)

lemma wedge_min (hk : k ≤ Fintype.card d) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |(B.compound k).toTest.minimum t 0 - ordinate (B.toTest.minimum t) k| ≤ C := by
  obtain ⟨C,hC⟩ := B.wedge k
  let e := Fintype.equivFin d
  let I : powersetCard d k := ⟨initialFinset e k, card_initialFinset e hk⟩
  refine ⟨C, fun t ht => ?_⟩
  obtain ⟨b,hb⟩ := B.toTest.minimizing t e
  have hw := hC t ht e b hb
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add', ← sum_initialFinset e _ hk]
    exact ((B.compound k).toTest.shortest t ((compoundBasis k b).ne_zero I)).trans
      (hw.upper I)
  · obtain ⟨x,hx,he⟩ := (B.compound k).toTest.exists_min_vector t
      (Fintype.card_pos_iff.mpr ⟨I⟩)
    obtain ⟨J,hJ⟩ : ∃ J, (compoundBasis k b).repr x J ≠ 0 := by
      by_contra! hc
      exact hx ((compoundBasis k b).repr.injective (by rw [map_zero]; ext; apply hc))
    rw [← he, sub_le_comm]
    exact le_trans (sub_le_sub
      (ordinate_le_sum (B.toTest.minimum_mono t) e J.property) le_rfl)
      (hw.lower J x hJ)

end BasisSystem

/-! ## From generic bounds to convergence -/

namespace AllGeneric
open TestSystem

variable [MinkowskiLaws.{0,0}] {E : LocalCoeff S} {A : TestSystem S d}

/-- A profile's first slope dominates average cost in some subspace
(by extracting a generic sequence from shortest vectors). -/
lemma average_le_first (h : AllGeneric E) (hA : A.DefinedOver E) (hd : 0 < Fintype.card d)
    {t α} (hp : A.Profile t α) :
    ∃ U : Submodule K (d → K), 0 < finrank K U ∧ A.cost U / finrank K U ≤ α 0 := by
  choose x hx he using fun n => A.exists_min_vector (t n) hd
  obtain ⟨φ,hφ,U,y,hesc,hy⟩ := escapes_in_subspace K x
  let f := (finBasis K U).equivFun
  let z n := f (y n)
  have hze : Escapes K z atTop := hesc.map (f := f.toLinearMap) f.surjective
  have hi (n) : incl U (z n) = x (φ n) := by
    change U.subtype (f.symm (f (y n))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact hy n
  have hz (n) : z n ≠ 0 := by
    intro hc
    exact hx (φ n) (by rw [← hi, hc, map_zero])
  refine ⟨U,?_,?_⟩
  · by_contra! hc
    exact hz 0 (funext fun i => False.elim (Nat.not_lt_zero _ (i.isLt.trans_le hc)))
  · have hp' := hp.comp hφ.tendsto_atTop
    obtain ⟨C,hC⟩ := A.restrict_ht_le U
    refine le_of_forall_lt_imp_le_of_dense fun s hs =>
      slope_le hp'.times (slope_linear hp'.times s) (hp'.tendsto _ hd) C ?_
    have hg := h _ _ (hA.restrict U) _ hp'.times z (Eventually.of_forall hz) hze s
      (by rwa [cost_restrict, Fintype.card_fin])
    filter_upwards [hg, hp'.times.eventually (eventually_gt_atTop 0)] with n hn ht
    rw [le_div_iff₀ ht] at hn
    have hle := hn.trans (hC _ _ (hz n))
    rwa [hi, Function.comp_apply, he] at hle

lemma first_converges (h : AllGeneric E) (hA : A.DefinedOver E) (hd : 0 < Fintype.card d) :
    ∃ a, Tendsto (fun t => A.minimum t 0 / t) atTop (𝓝 a) := by
  have hle {t u α β} (hp : A.Profile t α) (hq : A.Profile u β) : α 0 ≤ β 0 := by
    obtain ⟨U,hu,hb⟩ := h.average_le_first hA hd hq
    exact (hp.first_bound U hu).trans hb
  obtain ⟨_,α,hp⟩ := A.exists_profile
  exact ⟨α 0,limit_of_profiles hd fun _ _ hq => le_antisymm (hle hq hp) (hle hp hq)⟩

lemma basis_converges (h : AllGeneric E) (B : BasisSystem S d)
    (hB : B.toTest.DefinedOver E) : B.toTest.Converges := by
  by_contra hc
  obtain ⟨t,u,α,β,k,hp,hq,_,hk,_,hlt⟩ := B.toTest.divergence hc
  have hcard : 0 < Fintype.card (powersetCard d k) :=
    Fintype.card_pos_iff.mpr ⟨⟨_, card_initialFinset (Fintype.equivFin d) hk.le⟩⟩
  obtain ⟨a,ha⟩ := h.first_converges (B.compound_definedOver hB k) hcard
  obtain ⟨C,hC⟩ := B.wedge_min k hk.le
  have he {r γ} (hr : B.toTest.Profile r γ) : a = ordinate γ k :=
    tendsto_nhds_unique (ha.comp hr.times)
      (slope_congr hr.times (hr.ordinate_limit hk.le) C
        ((hr.times.eventually (eventually_ge_atTop 0)).mono fun n hn => hC _ hn))
  exact hlt.ne ((he hp).symm.trans (he hq))

lemma allConverge (h : AllGeneric E) : AllConverge E := by
  intro d _ A hA
  obtain ⟨B,hf,hg,hB⟩ := A.exists_basis
  exact (h.basis_converges B (hB E hA)).retract _ _ (by simp) hf hg

end AllGeneric
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Proof
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The polygon theorem

Assembly steps, conditional only on the Arith adelic minima laws.
For the box count see BoxCount.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

variable [Arith.Gauge.MinkowskiLaws.{0,0}]

theorem PolygonTheorem.assemblyStep : PolygonTheorem where
  equivs _ :=
    ⟨⟨JointSubspace.allGeneric, AllGeneric.joint⟩,
      ⟨AllGeneric.allConverge, fun h d _ A hA => (h d A hA).generic⟩⟩
  individual _ _ := TestSystem.HasLimits.polygon
  realizes A t := A.realizes t
  attained A t := A.attained t

theorem GeometryResults.assemblyStep : GeometryResults where
  polygon := PolygonTheorem.assemblyStep
  stableHull _ := TestSystem.Converges.stableHull
  retract := TestSystem.Converges.retract
  semistable := semistable_witness
  minimum_mono A t := A.minimum_mono t
  shortest A t := A.shortest t
  minimizing A t := A.minimizing t
  minsum A := A.minsum
  representative A := A.representative
  profile A := A.profile
  divergence A := A.divergence
  wedge B k := B.wedge k
  wedge_min B k := B.wedge_min k

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Loop_Spec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Cmd.run_nil _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Stage.orient_inclusion _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Stage.place_inclusion _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loop gate specification (paper 6 §i23)

The gate is to implement a loop simultaneously on

* a position or sheet register, via a modular action;
* the variables of a joint clock, via substitution by the loop's
  de Rham matrix on the slow variables.

The simultaneous action is mirrored at other embeddings, where
we must allow a larger noise set. We also use a buffer register.

Here we specify the property precisely (`Available`) and define a
class of primitive arms by it. In fact we require the property
even after the loop action has been inflated to another arm by
repetition as happens in tensor-product comparisons.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator

variable {K Y S : Type} [Field K] [NumberField K]
variable [Fintype Y] [DecidableEq Y] [Fintype S] [DecidableEq S]
variable {L V : ℕ} [NeZero V]

variable (i : RootI K) (A : Arm K Y) (v : InfinitePlace K)
variable (p : Pace L) (f : GL Y (ZMod V) →* Equiv.Perm S)

omit [NumberField K] in
theorem step_val (σ : qbar →+* ℂ) (g : GL Y ℤ) :
    (step A v V σ g).val =
      (A.orient v σ V)⁻¹ * g.val.map (Int.castRingHom _) * A.orient v σ V := by
  simp [step, reduce]

omit [NumberField K] in
@[simp] theorem step_high (g : GL Y ℤ) :
    step A v V (algebraMap qbar ℂ) g = reduce V g := by
  apply Units.ext
  simp [step_val, A.orient_high, reduce]

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Loop_Parameters
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Schedule for the loop gate

The arc property will supply a rectangular sandwich matrix to be turned
into a square loop gate. Here we set parameters and check all the margins
we'll need in this construction.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm


variable {L : ℕ}

theorem probe_pos (p : Pace L) : 1 ≤ probe p := Nat.ceil_pos.mpr p.light_pos

theorem retain_pos (p : Pace L) (i) : 0 < retain p i :=
  Nat.ceil_pos.mpr (mul_pos (pow_pos (lam_pos L) _) (by exact_mod_cast p.w_pos i))

theorem cap_eq (L c : ℕ) : cap L c = 2 ^ (1000 * c * R L) := by
  rw [cap, rate, ← pow_mul, mul_right_comm]

theorem cap_pos (L c : ℕ) : 1 ≤ cap L c := by rw [cap_eq]; exact pow_pos (by decide : 0 < (2:ℕ)) _

/-! ## Verification -/

private lemma clock_ok (L : ℕ) (Y : Type) [Fintype Y] :
    ∀ᶠ p in fast L, SmallClock (aMask p Y) (probe p) := by
  have h := light_aMask L Y
  filter_upwards [little_light_bound h zero_lt_one, h.card.bound_one,
    (h.card.mul (Sublight.const_pow h (max 1 (Fintype.card Y : ℝ)))).bound_one] with p ho hc hn
  rw [one_mul] at ho
  have hp : p.light ≤ probe p := Nat.le_ceil _
  exact ⟨Nat.cast_le.mp (ho.trans hp), hc.trans (Real.exp_le_exp.mpr hp),
    hn.trans (Real.exp_le_exp.mpr hp)⟩

private lemma light_le_M (L : ℕ) (C : ℝ) :
    ∀ᶠ p in fast L, C * p.light ≤ M p := by
  filter_upwards [M_eq L, ((light_little L).const_mul_left C).bound (pow_pos (lam_pos L) 20)]
    with p hm h
  rw [hm]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  exact (le_abs_self _).trans h

private lemma probe_le_M (L C : ℕ) :
    ∀ᶠ p in fast L, C * probe p ≤ M p := by
  filter_upwards [light_le_M L (C * 2)] with p h
  rw [mul_assoc] at h
  have h' : (probe p : ℝ) ≤ 2 * p.light :=
    (Nat.ceil_lt_add_one p.light_pos.le).le.trans
      (by linarith only [p.light_ge_one])
  exact_mod_cast (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg C)).trans h

private lemma vol_ok (L : ℕ) (Y : Type) [Fintype Y] (x c : ℝ) :
    ∀ᶠ p in fast L, (x * Fintype.card (aMask p Y).Idx) * (c * M p) ≤ exp (M p) := by
  have h := ((Sublight.const x).mul (light_aMask L Y).card).mul
    ((Sublight.const c).mul (sublight_M L))
  filter_upwards [h.bound_one, light_le_M L 1] with p hp h'
  rw [one_mul] at h'
  exact hp.trans (Real.exp_le_exp.mpr h')

private lemma gap {a b : ℕ} (h : b < a) (c : ℝ) (k : ℕ) :
    ∀ᶠ L in atTop, c * (m L : ℝ)^k * lam L ^ a ≤ lam L ^ b := by
  have ht := (lam_small k).const_mul c
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with L hL
  change c * (lam L * (m L : ℝ)^k) ≤ 1 at hL
  have hpos := (lam_pos L).le
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
  calc
    _ = (c * (lam L * (m L : ℝ)^k)) * lam L ^ a := by rw [pow_succ]; ring
    _ ≤ lam L ^ a := mul_le_of_le_one_left (by positivity) hL
    _ ≤ _ := pow_le_pow_of_le_one hpos (lam_le_one _) (by omega)

private lemma pay (c : ℝ) (k : ℕ) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, c * (m L : ℝ)^k * M p ≤ fee p := by
  filter_upwards [gap (by decide : 8 < 20) c k] with L h
  filter_upwards [M_eq L] with p hm
  rw [hm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

private lemma pay' (c : ℝ) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, c * M p ≤ fee p := by
  simpa only [pow_zero, mul_one] using pay c 0

private lemma order_ok (c : ℕ) :
    ∀ᶠ L in atTop, ∀ p : Pace L, ∀ i, c * M p / retain p i ≤ allowance p i := by
  filter_upwards [gap (by decide : 17 < 20) c 0] with L h p i
  rw [pow_zero, mul_one] at h
  have hr : lam L ^ 10 * p.w i ≤ retain p i := Nat.le_ceil _
  apply Nat.le_floor
  have := lam_pos L
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < retain p i by exact_mod_cast retain_pos p i)
  calc
    _ ≤ (c : ℝ) * M p := by exact_mod_cast Nat.div_mul_le_self _ _
    _ ≤ c * lam L ^ 20 * p.N := by rw [mul_assoc]; gcongr; exact M_le p
    _ ≤ lam L ^ 17 * p.N := by gcongr
    _ = lam L ^ 7 * p.D i * (lam L ^ 10 * p.w i) := by rw [← p.wD i]; ring
    _ ≤ _ := by gcongr

private lemma slice (L : ℕ) (Y : Type) (c : ℕ) (i : Samples L) :
    ∀ᶠ p in fast L,
      (aMask p Y).total i * ((c : ℝ) * retain p i + 1) ≤
        2*(c*2+1) * (m L : ℝ)^100 * lam L ^ 10 * p.N := by
  have hm : (1:ℝ) ≤ m L := by exact_mod_cast m_pos L
  have := lam_pos L
  filter_upwards [((tendsto_natCast_atTop_atTop.comp (tendsto_w i)).const_mul_atTop
    (pow_pos this 10)).eventually_ge_atTop 1] with p hw
  change 1 ≤ lam L ^ 10 * p.w i at hw
  have hr : (retain p i : ℝ) ≤ 2 * (lam L ^ 10 * p.w i) :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by rw [two_mul]; gcongr)
  calc
    _ ≤ (2 * (m L : ℝ)^100 * p.D i) *
        (c * (2 * (lam L ^ 10 * p.w i)) + lam L ^ 10 * p.w i) := by
          gcongr
          simp only [aMask, Seed.slowLen, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, two_mul, add_mul]
          gcongr
          exact le_self_pow₀ hm (by decide)
    _ = _ := by rw [← p.wD i]; ring

private lemma exact_ok (Y : Type) (c : ℕ) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L,
      (∑ i, (aMask p Y).total i * ((c : ℝ) * retain p i + 1)) ≤ fee p := by
  filter_upwards [gap (by decide : 8 < 10) (2*(c*2+1)) 101] with L h
  filter_upwards [eventually_all.mpr (slice L Y c)] with p hs
  apply le_trans (Finset.sum_le_sum (fun i _ => hs i))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg p.N))
  exact le_of_eq (by ring)

private lemma jets_ok (Y : Type) [Fintype Y] {c : ℕ} {q : ℝ} (hc : 2 ≤ c) (hq : 0 ≤ q) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, JetPlan p Y c q := by
  filter_upwards [pay' 1, pay' c, pay' (2+c+(q+2)*(1+c)), exact_ok Y c, order_ok c]
    with L hm hcm hlog hex ho
  filter_upwards [clock_ok L Y, vol_ok L Y 1 c, probe_le_M L 1, hm, hcm, hlog, hex]
    with p hclock hslots hd hm hcm hlog hex
  rw [one_mul] at hd hm hslots
  refine ⟨hclock, hslots, hc, hq, ?_, hex, ho p, hcm, hm, (probe_pos p).trans hd⟩
  calc
    _ ≤ M p + (M p : ℝ) + c * M p +
        (M p * (q+2) + (q+2) * (c * M p)) := by gcongr
    _ ≤ _ := le_trans (le_of_eq (by ring)) hlog

private lemma rank_ok {L : ℕ} (h : 0 < L) :
    2 ≤ rate L ∧ (2:ℝ) / rate L ≤ exp (-200 * R L) := by
  have hR := R_pos h
  have ha : 2 ≤ rate L := le_self_pow₀ (by decide) (by omega)
  refine ⟨ha, Real.log_le_iff_le_exp (by positivity) |>.mp ?_⟩
  rw [Real.log_div (by positivity) (by positivity), rate]
  push_cast
  rw [Real.log_pow]
  push_cast
  have hR' : (1:ℝ) ≤ R L := by exact_mod_cast hR
  nlinarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]

private lemma error_ok {L : ℕ} (h : 1 ≤ L) :
    ∀ᶠ p in fast L, exp (-((rate L : ℝ) * M p) + 100 * fee p) ≤ noise p := by
  have hR : L^2 ≤ R L := pow_le_pow_right₀ h (by decide)
  have hpos := R_pos h
  have hl := lam_pos L
  have hl1 := lam_le_one L
  have hi : 1 ≤ (lam L)⁻¹^3 := one_le_pow₀ ((one_le_inv₀ hl).mpr hl1)
  have ha : 2^7 * (lam L)⁻¹^23 ≤ rate L := by
    rw [lam, inv_inv, ← pow_mul, ← pow_add, rate]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ha' : 2^7 * (lam L)⁻¹^3 ≤ rate L * lam L ^ 20 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ha (pow_nonneg hl.le 20))
    exact le_of_eq (by field_simp)
  filter_upwards [M_eq L] with p hm
  apply Real.exp_le_exp.mpr
  rw [hm, fee, ← mul_assoc, ← mul_assoc, ← neg_mul, ← add_mul, ← neg_mul _ (p.N:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [ha', hi, show lam L ^ 8 ≤ 1 from pow_le_one₀ hl.le hl1]

private lemma cover_ok :
    ∀ᶠ L in atTop, ∀ p : Pace L, 100 * fee p ≤ cost p := by
  filter_upwards [gap (by decide : 7 < 8) 100 0] with L h p
  rw [pow_zero, mul_one] at h
  rw [fee, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

private lemma log_K :
    ∀ᶠ L in atTop, Real.log (K L (depth L)) ≤ (m L : ℝ)^2 := by
  filter_upwards [Kbits_upper, pow_le_m_nat 2 4, eventually_ge_atTop 1] with L hb h hL
  have hb' : Kbits L (depth L) ≤ m L ^ 2 :=
    (Nat.le_mul_of_pos_right _ (r_pos hL)).trans ((hb _ le_rfl).trans
      (by rw [mul_comm 4, mul_assoc, sq (m L)]; gcongr))
  rw [K_eq]
  push_cast
  rw [Real.log_pow]
  have : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) this).trans (by exact_mod_cast hb')

theorem scheduled (ι Y : Type) [Fintype ι] [DecidableEq ι] [Fintype Y]
    {c : ℕ} {q : ℝ} (hc : 2 ≤ c) (hq : 0 ≤ q) :
    ∀ᶠ L in atTop, 2 ≤ rate L ∧
      ∀ (V : ℕ) [NeZero V], V ≤ K L (depth L) →
        ∀ᶠ p in fast L, Schedule p ι Y V c q := by
  filter_upwards [jets_ok Y hc hq, pay (c+1) 2, log_K, cover_ok, eventually_ge_atTop 1]
    with L hj hp hl hcov hL
  obtain ⟨ha, hr⟩ := rank_ok hL
  refine ⟨ha, fun V _ hV => ?_⟩
  have hv : Real.log V ≤ (m L : ℝ)^2 :=
    (Real.log_le_log (by exact_mod_cast NeZero.pos V) (Nat.cast_le.mpr hV)).trans hl
  filter_upwards [hj, hp, probe_le_M L ((V * rate L)^c),
    vol_ok L Y (Fintype.card (Sheet ι V)) c, error_ok hL] with p hj hp ht hvol he
  refine ⟨hj, ha, hr, ht, ?_, by rwa [Fintype.card_prod, Nat.cast_mul], hcov p, he⟩
  apply le_trans _ hp
  rw [mul_right_comm _ ((m L : ℝ)^2), add_mul, add_mul, one_mul]
  exact add_le_add (by gcongr) (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hj.m_pos) (one_le_pow₀ (by exact_mod_cast m_pos L)))

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Loop_Representation
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.L_central _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.L_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.act_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.drift_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.drift_yStep _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The polynomial representation used for the loop gate

The clock representation for a family of matrices, one per sample. We
need two universal integral polynomial matrices:

1. for one matrix per sample; for endpoint frame bounds;
2. for one primitive matrix repeated and embedded; to test the arc property.

The log-norm and degree bounds work uniformly for the two.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm


variable {I C Y : Type} [Fintype I] [Fintype C] [Fintype Y]
variable {R S : Type} [CommSemiring R] [CommSemiring S]
variable (k : Clock I C Y)

lemma rep_mul (A B : I → Matrix Y Y R) :
    rep k (A * B) = rep k A * rep k B := by
  simp only [rep, Pi.mul_apply, transpose_mul, Clock.yLift_mul]

lemma rep_one [DecidableEq I] [DecidableEq C] [DecidableEq Y] :
    rep (R := R) k 1 = 1 := by
  simp only [rep, Pi.one_apply, transpose_one, Clock.yLift_one]

lemma rep_map (A : I → Matrix Y Y R) (f : R →+* S) :
    (rep k A).map f = rep k (fun i => (A i).map f) :=
  k.yLift_map _ f

variable {d : ℕ} {k}

/-- Our universal inputs use just entries of degree one and norm one
or smaller. -/
lemma rep_poly_small (h : SmallClock k d) {V : Type} {A : I → Matrix Y Y (MvPolynomial V ℤ)}
    (hA : ∀ i x y, (A i x y).totalDegree ≤ 1 ∧ ‖A i x y‖ ≤ 1) (u v) :
    (rep k A u v).totalDegree ≤ d ∧ ‖rep k A u v‖ ≤ exp d := by
  classical
  constructor
  · refine le_trans (k.degree_aff_le (D := 1) ?_ (by simp) u v) (by simpa using h.order)
    intro x y
    rw [Clock.yMat_eq, blockDiagonal_apply]
    split
    · rcases x with ⟨c|x, i⟩ <;> rcases y with ⟨c'|y, j⟩
      · rw [fromBlocks_apply₁₁, one_apply]
        split <;> simp
      · simp
      · simp
      · exact (hA i y x).1
    · simp
  · refine (entry_le_opNorm _ u v).trans ((k.norm_yLift_le (le_max_left ..) ?_).trans h.norm)
    intro i
    refine le_max_of_le_right ?_
    simpa using opNorm_le_card (A := (A i)ᵀ) zero_le_one (fun x y => (hA i y x).2)

section Universal
open MvPolynomial

variable {R : Type} [CommRing R]

lemma rep_eval [Algebra ℤ R] (A : I → Matrix Y Y R) (u v : k.Idx) :
    rep k A u v =
      aeval (fun p : I × Y × Y => A p.1 p.2.1 p.2.2) (rep k (varMatrices I Y) u v) := by
  let f : MvPolynomial (I × Y × Y) ℤ →+* R := (aeval (fun p : I × Y × Y => A p.1 p.2.1 p.2.2)).toRingHom
  have hv : (fun i => (varMatrices I Y i).map f) = A := by
    ext i x y
    simp [varMatrices, f]
  exact (congrArg (fun M => M u v) ((rep_map k _ f).trans (congrArg (rep k) hv))).symm

lemma rep_series_bound (h : SmallClock k d) {K : Type} [Field K] (σ : K →+* ℂ)
    (A : I → Matrix Y Y (PowerSeries K)) {a : ℝ} (ha : 0 ≤ a)
    (hA : ∀ i x y n, ‖σ (PowerSeries.coeff n (A i x y))‖ ≤ exp (a + a * n)) (u v) (n : ℕ) :
    ‖σ (PowerSeries.coeff n (rep k A u v))‖ ≤ exp (d + (d:ℝ) + n + (d * a + a * n)) := by
  obtain ⟨hd, hn⟩ := rep_poly_small h (A := varMatrices I Y) (by simp [varMatrices]) u v
  rw [rep_eval A]
  exact norm_map_coeff_aeval_le σ ha (x := fun p : I × Y × Y => A p.1 p.2.1 p.2.2)
    (fun p n _ => hA _ _ _ n) hd hn

end Universal

open Topology MvPolynomial in
lemma rep_tendsto {T : Type} [CommRing T] [TopologicalSpace T] [IsTopologicalRing T]
    {α : Type*} {l : Filter α} {A : α → I → Matrix Y Y T} {B : I → Matrix Y Y T}
    (h : ∀ i x y, Tendsto (fun a => A a i x y) l (𝓝 (B i x y))) (u v : k.Idx) :
    Tendsto (fun a => rep k (A a) u v) l (𝓝 (rep k B u v)) := by
  conv => enter [1, a]; rw [rep_eval]
  rw [rep_eval B]
  induction rep k (varMatrices I Y) u v using MvPolynomial.induction_on with
  | C => simp [tendsto_const_nhds]
  | add _ _ hx hy => simpa only [map_add] using hx.add hy
  | mul_X _ p hx => simpa only [map_mul, aeval_X] using hx.mul (h p.1 p.2.1 p.2.2)

section ArcTest
open Groups MvPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq Y]
variable (k) {a : ι → ℕ} {b : Y → ℕ} (r : Repeat a b)

lemma run_repTest {T : Type} [CommRing T] (g : GL ι T) :
    run (repTest k r) g = rep k fun _ => r.lift g.val := by
  let f := (aeval (glEntries g) (R := ℤ)).toRingHom
  change (rep k fun _ => r.lift _).map f = _
  rw [rep_map, ← r.lift_map]
  have : (of fun x y => X (false,x,y)).map f = g.val := by ext; simp [f, glEntries]
  rw [this]

variable {k}

lemma test_repTest [DecidableEq I] [DecidableEq C] (h : SmallClock k d) :
    Test a d (repTest k r) := by
  let z : Arc.Poly ι ι := of fun x y => X (false,x,y)
  have hs := rep_poly_small h (A := fun _ => r.lift z) (by
    intro _ i j
    rcases r.entry i j with he|⟨x,y,he⟩
    · rw [he, one_apply]
      split <;> simp
    · simp [he, z])
  refine ⟨fun u v => (hs u v).1, fun u v => (hs u v).2, h.card, ?_, ?_⟩
  · rw [run_repTest, Units.val_one, r.lift_one]
    exact rep_one k
  · intro g h _ _
    rw [run_repTest, run_repTest, run_repTest, Units.val_mul, r.lift_mul]
    exact rep_mul ..

end ArcTest

section Frames

variable (k) (m : ℕ)

lemma frame_mul (A B : I → Matrix Y Y (PowerSeries R)) :
    frame k m (A * B) = frame k m A * frame k m B := by
  rw [frame, rep_mul, jetMat_mul]; rfl

lemma frame_one [DecidableEq I] [DecidableEq C] [DecidableEq Y] :
    frame (R := R) k m 1 = 1 := by
  rw [frame, rep_one, jetMat_one]

open PowerSeries in
lemma frame_filtered [DecidableEq Y] {T : Type} [CommRing T]
    (A : I → Matrix Y Y (PowerSeries T)) {l : I → ℕ} (hl : ∀ i, 0 < l i)
    (hA : ∀ i x y, X ^ l i ∣ (A i - 1) x y)
    {q : I → ℕ} (hq : ∀ i, m / l i ≤ q i) (u v) :
    Clock.Filtered q (cut (frame k m A) u v) := by
  have he : cut (frame k m A) u v =
      if (v:ℕ) ≤ u then (rep k A).map (coeff ((u:ℕ)-v)) else 0 := by
    ext
    rw [cut_apply, frame, jetMat_apply]
    split <;> rfl
  rw [he]
  split
  · refine (k.filtered_yLift_coeff (M := fun i => (A i)ᵀ) hl ?_ _).mono (fun i =>
      (Nat.div_le_div_right ((Nat.sub_le ..).trans u.isLt.le)).trans (hq i))
    intro i x y
    simpa [one_apply, eq_comm] using hA i y x
  · exact Clock.Filtered.zero

lemma frame_map (A : I → Matrix Y Y (PowerSeries R)) (f : R →+* S) :
    (frame k m A).map f = frame k m (fun i => (A i).map (PowerSeries.map f)) := by
  rw [frame, ←jetMat_map, rep_map, frame]

open Topology
variable {α : Type*} {l : Filter α}

lemma tendsto_matrix_iff {ι κ T : Type*} [TopologicalSpace T]
    {f : α → Matrix ι κ T} {g : Matrix ι κ T} :
    Tendsto f l (𝓝 g) ↔ ∀ i j, Tendsto (fun a => f a i j) l (𝓝 (g i j)) := by
  refine (tendsto_pi_nhds (f := fun a i j => f a i j) (g := fun i j => g i j)).trans ?_
  exact forall_congr' fun _ => tendsto_pi_nhds

open PowerSeries.WithPiTopology in
lemma frame_tendsto {A : α → I → Matrix Y Y (PowerSeries R)}
    {B : I → Matrix Y Y (PowerSeries R)} (f : R →+* ℂ)
    (h : ∀ i x y n, Tendsto (fun a => f (PowerSeries.coeff n (A a i x y))) l
      (𝓝 (f (PowerSeries.coeff n (B i x y))))) :
    Tendsto (fun a => (frame k m (A a)).map f) l (𝓝 ((frame k m B).map f)) := by
  rw [tendsto_matrix_iff]
  intro u v
  simp only [frame_map]
  simp only [frame, jetMat_apply]
  split
  · refine (tendsto_iff_coeff_tendsto ..).mp (rep_tendsto ?_ _ _) _
    intro i x y
    rw [tendsto_iff_coeff_tendsto]
    simpa using h i x y
  · exact tendsto_const_nhds

end Frames

/-! ## Clearing a frame -/

namespace Paid

variable {ι κ κ' ι' : Type*} {A : Matrix ι κ qbar} {a b : ℝ}

lemma mono (h : Paid a A) (hle : a ≤ b) : Paid b A :=
  let ⟨d,hd,hA⟩ := h
  ⟨d, hd.mono hle, hA⟩

lemma integral (h : ∀ u v, IsIntegral ℤ (A u v)) : Paid 0 A :=
  ⟨1, Den.one, fun u v => (one_mul (A u v)).symm ▸ h u v⟩

lemma one [DecidableEq ι] : Paid 0 (1 : Matrix ι ι qbar) := by
  apply integral
  intro u v
  rw [one_apply]
  split
  · exact isIntegral_one
  · exact isIntegral_zero

lemma add {B} (hA : Paid a A) (hB : Paid b B) : Paid (a+b) (A+B) := by
  obtain ⟨d,hd,hA⟩ := hA
  obtain ⟨e,he,hB⟩ := hB
  refine ⟨d*e, hd.mul he, fun u v => ?_⟩
  rw [Matrix.add_apply, mul_add, mul_assoc d e (B u v), mul_comm d e, mul_assoc]
  exact (he.integral.mul (hA u v)).add (hd.integral.mul (hB u v))

lemma mul [Fintype κ] {B : Matrix κ κ' qbar} (hA : Paid a A) (hB : Paid b B) :
    Paid (a+b) (A*B) := by
  obtain ⟨d,hd,hA⟩ := hA
  obtain ⟨e,he,hB⟩ := hB
  refine ⟨d*e, hd.mul he, fun u v => ?_⟩
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine IsIntegral.sum _ (fun i _ => ?_)
  rw [mul_mul_mul_comm]
  exact (hA u i).mul (hB i v)

/-- Entries copied or zero. -/
lemma transport (h : Paid a A) (B : Matrix ι' κ' qbar)
    (hB : ∀ u v, B u v = 0 ∨ ∃ x y, B u v = A x y) : Paid a B := by
  obtain ⟨d,hd,h⟩ := h
  refine ⟨d, hd, fun u v => ?_⟩
  rcases hB u v with h0|⟨x,y,h1⟩
  · rw [h0, mul_zero]; exact isIntegral_zero
  · rw [h1]; exact h x y

end Paid

section FramePay
open PowerSeries

variable (k) (m : ℕ) [DecidableEq I]

private lemma frame_single_paid (i : I) (A : I → Matrix Y Y (PowerSeries qbar))
    {d : qbar} {b : ℝ} (hd : Den b d)
    (h : ∀ j x y, Grade d (if j = i then 1 else 0) (A j x y)) :
    Paid (k.total i * b) (frame k m A) := by
  refine ⟨_, hd.pow _, fun u v => ?_⟩
  rw [frame, jetMat_apply]
  split
  case isFalse => rw [mul_zero]; exact isIntegral_zero
  refine k.yLift_graded (Grade d) ?_ ?_ ?_ ?_ ?_ i (fun j x y => h j y x) u.1 v.1 _
  · intro n j
    rw [map_zero, mul_zero]
    exact isIntegral_zero
  · intro j
    rw [pow_zero, one_mul, coeff_one]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  · intro _ _ _ ha hb j
    rw [map_add, mul_add]
    exact (ha j).add (hb j)
  · intro _ _ _ _ ha hb j
    rw [pow_add, coeff_mul, Finset.mul_sum]
    refine IsIntegral.sum _ (fun _ _ => ?_)
    rw [mul_mul_mul_comm]
    exact (ha _).mul (hb _)
  · intro l n _ ha hle j
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact (hd.integral.pow _).mul (ha j)

omit [DecidableEq I] in
lemma frame_paid (A : I → Matrix Y Y (PowerSeries qbar)) (b : I → ℝ)
    (h : ∀ i, ∃ d, Den (b i) d ∧ ∀ x y n, IsIntegral ℤ (d * coeff n (A i x y))) :
    Paid (∑ i, k.total i * b i) (frame k m A) := by
  classical
  let F (s : Finset I) (i : I) := if i ∈ s then A i else 1
  suffices ∀ s, Paid (∑ i ∈ s, k.total i * b i) (frame k m (F s)) by
    have hu : F Finset.univ = A := by funext i; simp [F]
    exact hu ▸ this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, show F ∅ = 1 by funext i; simp [F], frame_one]
    exact Paid.one
  | insert i s hi ih =>
    have hf : F (insert i s) = F {i} * F s := by
      funext j
      by_cases hji : j = i
      · simp [F, hji, hi]
      · simp [F, hji]
    rw [Finset.sum_insert hi, hf, frame_mul]
    obtain ⟨d,hd,h⟩ := h i
    refine Paid.mul (frame_single_paid k m i _ hd ?_) ih
    intro j x y n
    by_cases hji : j = i
    · simpa [F, hji] using h x y n
    · simp only [F, Finset.mem_singleton, ite_eq_right hji, pow_zero, one_mul, one_apply]
      split
      · rw [coeff_one]
        split
        · exact isIntegral_one
        · exact isIntegral_zero
      · rw [map_zero]
        exact isIntegral_zero

end FramePay

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary matrix-approximation lemmas

See `Near.mul` for a product rule that only needs norm bounds on
one side of both approximations, e.g., `A` and `B` but not `A'` or `B'`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section rank

variable [Field K] [Fintype n]

theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

namespace LowRank

theorem mono (h : LowRank r A) (hrs : r ≤ s) : LowRank s A := le_trans h hrs

theorem width (A : Matrix m n K) : LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width

theorem add (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A+B) := by
  have H := (Nat.cast_le (α:=ℝ)).mpr (rank_add_le A B)
  rw [Nat.cast_add] at H
  exact H.trans (add_le_add h h')

theorem mul_right [Fintype p] (h : LowRank r A) (B : Matrix n p K) : LowRank r (A * B) :=
  (Nat.cast_le.mpr (A.rank_mul_le_left B)).trans h

theorem mul_left [Fintype m] (h : LowRank r A) (B : Matrix p m K) : LowRank r (B * A) :=
  (Nat.cast_le.mpr (B.rank_mul_le_right A)).trans h

theorem mul [Fintype p] (A : Matrix m p K) (B : Matrix p n K) :
    LowRank (Fintype.card p) (A * B) :=
  (width A).mul_right B

theorem smul (h : LowRank r A) (c : K) : LowRank r (c • A) := by
  classical
  simpa only [Matrix.mul_smul, Matrix.mul_one] using
    h.mul_right (c • (1 : Matrix n n K))

theorem neg (h : LowRank r A) : LowRank r (-A) := by simpa using h.smul (-1)

end LowRank
end rank

section small

variable [NormedField K]

theorem norm_mul_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x*y‖ ≤ exp (a+b) := by
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le

theorem norm_add_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x+y‖ ≤ exp (max a b + 1) := by
  rw [Real.exp_add]
  calc
    _ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
    _ ≤ exp (max a b) + exp (max a b) :=
      add_le_add (hx.trans (Real.exp_le_exp.mpr (le_max_left ..)))
        (hy.trans (Real.exp_le_exp.mpr (le_max_right ..)))
    _ ≤ _ := by
      simpa only [mul_add, mul_one] using
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (max a b)).le

theorem norm_finset_sum_le_exp {T : Finset ι} {f : ι → K}
    (h : ∀ i ∈ T, ‖f i‖ ≤ exp a) :
    ‖∑ i ∈ T, f i‖ ≤ exp (a + log T.card) := by
  refine (norm_sum_le_of_le T h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rcases (Nat.cast_nonneg (α:=ℝ) T.card).eq_or_lt with he|hp
  · rw [← he, zero_mul]
    exact (Real.exp_pos _).le
  · rw [Real.exp_add, Real.exp_log hp, mul_comm]

theorem norm_sum_le_exp [Fintype ι] {f : ι → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    ‖∑ i, f i‖ ≤ exp (a + log (Fintype.card ι)) :=
  norm_finset_sum_le_exp (fun i _ => h i)

namespace MatSmall

theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)

theorem neg (h : MatSmall a A) : MatSmall a (-A) := by
  intro i j; simpa using h i j

theorem add (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A+B) :=
  fun i j => norm_add_le_exp (h i j) (h' i j)

theorem sub (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A-B) := by rw [sub_eq_add_neg]; exact h.add h'.neg

theorem mul [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a+b + log (Fintype.card n)) (A*B) := by
  intro i j; rw [Matrix.mul_apply]
  exact norm_sum_le_exp (fun k => norm_mul_le_exp (h i k) (h' k j))

theorem transpose (h : MatSmall a A) : MatSmall a Aᵀ := fun i j => h j i

theorem submatrix (h : MatSmall a A) (f : p → m) (g : q → n) :
    MatSmall a (A.submatrix f g) :=
  fun i j => h (f i) (g j)

end MatSmall
end small

section near

variable [NormedField K] [Fintype n]

namespace Near

@[symm]
theorem symm (h : Near r a A B) : Near r a B A := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨-X, hX.neg, by rw [show B-A - -X = -(A-B-X) by abel]; exact e.neg⟩

theorem mul_right [Fintype p] {B : Matrix n p K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (a+b + log (Fintype.card n)) (A*B) (A'*B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right B, by simpa only [Matrix.sub_mul] using e.mul hB⟩

theorem mul_left [Fintype m] {B : Matrix p m K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (b+a + log (Fintype.card m)) (B*A) (B*A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left B, by simpa only [Matrix.mul_sub] using hB.mul e⟩

end Near
end near

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Loop_Endpoint
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.IntermediateField.instIsAlgClosedSubtypeMemAcl _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inl _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inr _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.act_one _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tuning at the endpoints

We will modify both endpoint jet frames from the sandwich. First lift
the endpoint series matrix by the repetition, and only retain it
exactly up to order `retain` (different at each sample). This keeps
the denominator manageable through the clock representation, while
extending the series by arbitrary integral coefficients. We tune all
higher coefficients to approximate the originals **arbitrarily well**
in one complex embedding; their conjugate sizes don't grow with the
precision, thanks to unrestricted field degree.

The resulting patch:

* costs little in denominator;
* tends to the intended jet matrix at high, as tuning improves;
* at every embedding is obtained from that jet matrix by multiplication
on either side by a correction matrix; this has controlled size, and
its blocks on clocks are filtered.

Cf. paper 6 §i26. Here we tune directly on the underlying series entries.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm


open Topology MatrixApprox

lemma den_of_height [Gauge.ScalarCover.{0}] {ι : Type} [Finite ι] (x : ι → qbar)
    {b : ℝ} (h : affineHeight x + 1 ≤ b) :
    ∃ d, Den b d ∧ ∀ i, IsIntegral ℤ (d * x i) := by
  obtain ⟨d,h0,h1,h2,h3⟩ := exists_denom_qbar x
  exact ⟨d, Den.mono ⟨h0,h1,h2⟩ h, h3⟩

lemma tuned_integral (s : ℕ) (z : ℂ) : IsIntegral ℤ (tuned s z) :=
  (tuneRoot z (Real.exp_pos (-(s:ℝ)))).choose_spec.2.1

lemma tuned_small (s : ℕ) {z : ℂ} {a : ℝ} (ha : 0 ≤ a) (h : ‖z‖ ≤ exp a)
    (σ : qbar →+* ℂ) : ‖σ (tuned s z)‖ ≤ exp (a + 2) := by
  refine ((tuneRoot z (Real.exp_pos (-(s:ℝ)))).choose_spec.2.2 σ).trans ?_
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp 2, Real.one_le_exp ha]

lemma tuned_limit (z : ℂ) : Tendsto (fun s => inc (tuned s z)) atTop (𝓝 z) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun s => (tuneRoot z (Real.exp_pos (-(s:ℝ)))).choose_spec.1)
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)

variable {ι Y : Type} [Fintype ι] [Fintype Y] [DecidableEq ι] [DecidableEq Y]
variable {t : Transition ι} {h : Hol ι} {a : ι → ℕ} {b : Y → ℕ}
variable {L c n : ℕ} {p : Pace L} {q : ℝ}

lemma loss_nonneg (t : Transition ι) (c : ℕ) : 0 ≤ loss t c := by unfold loss; positivity

open PowerSeries

open Groups in
private lemma apt_of_light [Gauge.ScalarCover.{0}] [NumberField t.K]
    (hh : Light t c h) : Apt (loss t c) c h := by
  let f (s : ℕ) := fun p : (Bool × ι × ι) × Fin s => coeff p.2 (glEntries h p.1)
  have hb (σ : qbar →+* ℂ) (v) (n : ℕ) :
      ‖σ (coeff n (glEntries h v))‖ ≤ exp (loss t c + loss t c * n) := by
    refine le_trans (Emb.abv_le_numberField ⟨none, σ⟩ (Set.finite_range (f (n+1))) t.K
      (fun g hg i => ⟨i, ((mem_GK _).mp hg _ (hh.inField _ _)).symm⟩)
      (v,⟨n,Nat.lt_succ_self n⟩)) ?_
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left (hh.height _) (Nat.cast_nonneg _)).trans
      (le_of_eq (by unfold loss; push_cast <;> ring))
  refine ⟨fun σ x y => hb σ (false,x,y), fun σ x y => hb σ (true,x,y), fun s => ?_⟩
  obtain ⟨d,hd,hcost⟩ := den_of_height (f s) (add_le_add_left (hh.height s) 1)
  exact ⟨d, hd, fun x y n hn => hcost ((false,x,y),⟨n,hn⟩)⟩

private lemma Tame.lift {H : Matrix ι ι (PowerSeries qbar)} (ht : Tame q H)
    (r : Repeat a b) (hq : 0 ≤ q) : Tame q (r.lift H) := by
  intro σ x y n
  rcases r.entry x y with e|⟨x',y',e⟩
  · rw [e, one_apply]
    have : 1 ≤ exp (q + q * n) := Real.one_le_exp (by positivity)
    split
    · rw [coeff_one]
      split
      · rwa [map_one, norm_one]
      · rw [map_zero, norm_zero]; positivity
    · rw [map_zero, map_zero, norm_zero]; positivity
  · rw [e]
    exact ht ..

private lemma Apt.lift (ha : Apt q c h) (r : Repeat a b) (hq : 0 ≤ q) :
    Apt q c (r.liftGL h) := by
  refine ⟨ha.tame.lift r hq, by rw [← map_inv]; exact ha.inv.lift r hq, fun s => ?_⟩
  obtain ⟨d,hd,h⟩ := ha.initial s
  refine ⟨d,hd,fun x y n hn => ?_⟩
  rw [Repeat.coe_liftGL]
  rcases r.entry x y with e|⟨x',y',e⟩
  · rw [e, one_apply]
    split
    · rw [coeff_one]
      split
      · rw [mul_one]; exact hd.integral
      · rw [mul_zero]; exact isIntegral_zero
    · rw [map_zero, mul_zero]; exact isIntegral_zero
  · rw [e]
    exact h _ _ _ hn

private lemma tuneSlice {H : Hol Y} (ha : Apt q c H) (hq : 0 ≤ q) (k : ℕ) :
    ∃ A : ℕ → Matrix Y Y (PowerSeries qbar),
      (∀ s, Tame (q+2) (A s)) ∧
      (∀ s x y, X ^ k ∣ (A s - H.val) x y) ∧
      (∀ s, ∃ d, Den (c * (k:ℝ) + 1) d ∧
        ∀ x y n, IsIntegral ℤ (d * coeff n (A s x y))) ∧
      ∀ x y n, Tendsto (fun s => inc (coeff n (A s x y))) atTop
        (𝓝 (inc (coeff n (H.val x y)))) := by
  let A s := Matrix.of fun x y => mk fun n =>
    if n < k then coeff n (H.val x y) else tuned s (inc (coeff n (H.val x y)))
  refine ⟨A, fun s σ x y n => ?_, fun s x y => ?_, fun s => ?_, fun x y n => ?_⟩
  · simp only [A, of_apply, coeff_mk]
    split
    · exact (ha.tame σ x y n).trans (Real.exp_le_exp.mpr (by gcongr <;> linarith))
    · exact (tuned_small s (by positivity) (ha.tame inc x y n) σ).trans
        (Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) n]))
  · rw [X_pow_dvd_iff]
    intro n hn
    simp [A, hn]
  · obtain ⟨d,hd,h⟩ := ha.initial k
    refine ⟨d,hd,fun x y n => ?_⟩
    simp only [A, of_apply, coeff_mk]
    split
    · exact h _ _ _ ‹_›
    · exact hd.integral.mul (tuned_integral ..)

  · by_cases hn : n < k
    · simp [A, hn]
    · simpa [A, hn] using tuned_limit (inc (coeff n (H.val x y)))

lemma log_card_le {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 ≤ b)
    (h : (Fintype.card ι : ℝ) ≤ exp b) : Real.log (Fintype.card ι) ≤ b := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with e|e
  · rwa [e, Nat.cast_zero, Real.log_zero]
  · exact (Real.log_le_iff_le_exp (by positivity)).mpr h

omit [DecidableEq Y] in
lemma JetPlan.fee_ge_one (hp : JetPlan p Y c q) : 1 ≤ fee p :=
  le_trans (by exact_mod_cast hp.m_pos) hp.m_ok

omit [DecidableEq Y] in
private lemma frame_size (hp : JetPlan p Y c q) (hn : n ≤ c * M p)
    {A : Samples L → Matrix Y Y (PowerSeries qbar)} {q' : ℝ}
    (hq : 0 ≤ q') (hq' : q' ≤ q+2)
    (h : ∀ i, Tame q' (A i)) (σ : qbar →+* ℂ) :
    MatSmall (fee p) ((frame (aMask p Y) n A).map σ) := by
  intro u v
  rw [map_apply, frame, jetMat_apply]
  split
  · have : (↑((u.2 : ℕ) - v.2) : ℝ) ≤ c * (M p : ℝ) := by
      exact_mod_cast (Nat.sub_le ..).trans (u.2.isLt.le.trans hn)
    refine (rep_series_bound hp.clock σ A hq (fun i => h i σ) _ _ _).trans
      (Real.exp_le_exp.mpr (le_trans ?_ hp.loglog))
    gcongr
    exact hq.trans hq'
  · rw [map_zero, norm_zero]; positivity

private lemma okay_of_mul (hp : JetPlan p Y c q) (hn : n ≤ c * M p)
    {A B : Samples L → Matrix Y Y (PowerSeries qbar)} {σ : qbar →+* ℂ}
    (ha : MatSmall (fee p) ((frame (aMask p Y) n A).map σ))
    (hb : MatSmall (fee p) ((frame (aMask p Y) n B).map σ))
    (h : ∀ i x y, X ^ retain p i ∣ (A i * B i - 1) x y) :
    Okay ((frame (aMask p Y) n (A * B)).map σ) where
  small := by
    rw [frame_mul, Matrix.map_mul]
    have hl : Real.log (Fintype.card (Local p Y n)) ≤ fee p := by
      apply le_trans _ hp.m_ok
      apply log_card_le (by positivity)
      simp only [Local, Clk, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (Nat.cast_nonneg _))
        hp.slots
    refine (ha.mul hb).mono ?_
    unfold Local Clk at hl
    linarith only [hl]
  filtered u v :=
    (frame_filtered _ n (A * B) (retain_pos p) h
      (fun i => (Nat.div_le_div_right hn).trans (hp.order i)) u v).map σ

private lemma patch_of_apt (hp : JetPlan p Y c q) (hn : n ≤ c * M p)
    {H : Hol Y} (ha : Apt q c H) :
    Nonempty (Patch (frame (aMask p Y) n (fun _ => H.val))) := by
  let T : Samples L → Matrix Y Y (PowerSeries qbar) := fun _ => H.val
  let B : Samples L → Matrix Y Y (PowerSeries qbar) := fun _ => (H⁻¹).val
  have tb (i) : T i * B i = 1 := H.val_inv
  have bt (i) : B i * T i = 1 := H.inv_val
  have tb' : T * B = 1 := funext tb
  have bt' : B * T = 1 := funext bt
  change Nonempty (Patch (frame (aMask p Y) n T))
  choose D hD hdiv hcost hlim using fun i => tuneSlice ha hp.q_ok (retain p i)
  let A (s : ℕ) (i) := D i s
  have hA (s) := frame_size hp hn (A := A s) (add_nonneg hp.q_ok (by norm_num)) le_rfl (fun i => hD i s)
  have hB := frame_size hp hn (A := B) hp.q_ok (le_add_of_nonneg_right (by norm_num))
    (fun _ => ha.inv)
  refine ⟨fun s => frame (aMask p Y) n (A s), fun s => ?_, ?_, fun s σ => ?_, fun s σ => ?_⟩
  · exact (frame_paid _ _ _ _ (fun i => hcost i s)).mono hp.exact_cost
  · exact frame_tendsto _ _ inc hlim
  · refine ⟨_, okay_of_mul hp hn (hA s σ) (hB σ) ?_, ?_⟩
    · intro i x y
      rw [←tb i, ← sub_mul, Matrix.mul_apply]
      exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_left (hdiv i s x j) _)
    · rw [←Matrix.map_mul, ←frame_mul, mul_assoc, bt', mul_one]
  · refine ⟨_, okay_of_mul hp hn (hB σ) (hA s σ) ?_, ?_⟩
    · intro i x y
      rw [←bt i, ←mul_sub, Matrix.mul_apply]
      exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_right (hdiv i s j y) _)
    · rw [←Matrix.map_mul, ←frame_mul, ← mul_assoc, tb', one_mul]

theorem patchable [Gauge.ScalarCover.{0}] [NumberField t.K]
    (r : Repeat a b) (hh : Light t c h)
    (hp : JetPlan p Y c (loss t c)) (hn : n ≤ c * M p) :
    Nonempty (Patch (jetMat n (run (repTest (aMask p Y) r) h))) := by
  rw [run_repTest]
  rw [←Repeat.coe_liftGL, ←frame]
  exact patch_of_apt hp hn ((apt_of_light hh).lift r hp.q_ok)

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MatrixApprox_Factor
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rank factorizations

* Factor a matrix through scalars indexed by any finite set of sufficient size
  (`LowRank.factor`, and `LowRank.factor_small` controlling the factors).
* Select a maximal minor; both corresponding row and column expansions
  have coefficients bounded by 1.
* Rank lower bound witness: a two-sided operation producing an identity.
* The `basisMap` for an index function and extensions by zero.
* Applications to block diagonals.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q K : Type*} {A : Matrix m n K}

section basisMap

section

variable [Semiring K]

theorem basisMap_transpose_mul [Fintype m] (f : p → m) (A : Matrix m n K) :
    (basisMap K f)ᵀ * A = A.submatrix f id := by
  classical
  ext
  simp [mul_apply, basisMap_apply]

variable {f : m → p}

theorem basisMap_left_inv [Fintype p] [DecidableEq m] (hf : Function.Injective f) :
    (basisMap K f)ᵀ * basisMap K f = 1 := by
  classical
  rw [basisMap_transpose_mul]
  ext i j
  simp only [submatrix_apply, id_eq, basisMap_apply, one_apply, hf.eq_iff]

variable [Fintype m]

theorem basisMap_mul_apply (hf : Function.Injective f) (A : Matrix m n K) (i j) :
    (basisMap K f * A) (f i) j = A i j := by
  classical
  simp [mul_apply, basisMap_apply, hf.eq_iff]

theorem basisMap_mul_apply_of_notMem {i} (hi : i ∉ Set.range f)
    (A : Matrix m n K) (j) :
    (basisMap K f * A) i j = 0 := by
  classical
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [basisMap_apply, ite_eq_right (fun e => hi ⟨k, e.symm⟩), zero_mul]

theorem extend_mul_extend [Fintype p] (hf : Function.Injective f)
    (X : Matrix n m K) (Y : Matrix m q K) :
    X * (basisMap K f)ᵀ * (basisMap K f * Y) = X * Y := by
  classical
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y, basisMap_left_inv hf, Matrix.one_mul]

end

section

variable [NormedField K] {a r : ℝ}

theorem MatSmall.extend_rows [Fintype m] {f : m → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (basisMap K f * A) := by
  intro i j
  by_cases hi : i ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hi
    rw [basisMap_mul_apply hf]; exact h i j
  · rw [basisMap_mul_apply_of_notMem hi, norm_zero]
    exact (Real.exp_pos _).le

theorem MatSmall.extend_cols [Fintype n] {f : n → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (A * (basisMap K f)ᵀ) := by
  simpa only [transpose_mul, transpose_transpose] using (h.transpose.extend_rows hf).transpose

end

end basisMap

theorem range_le_iff_exists_mul [CommSemiring K] [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix m p K) :
    A.mulVecLin.range ≤ B.mulVecLin.range ↔ ∃ X : Matrix p n K, B * X = A := by
  constructor
  · intro h
    rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff] at h
    change ∀ i, ∃ x, B *ᵥ x = A.col i at h
    choose x hx using h
    exact ⟨(Matrix.of x)ᵀ, Matrix.ext fun i j => congrFun (hx j) i⟩
  · rintro ⟨X, rfl⟩
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

section rank

variable [Field K] [Fintype n] [Fintype p]

theorem exists_factor_cols (g : p → n) (h : A.rank ≤ (A.submatrix id g).rank) :
    ∃ Y : Matrix p n K, A.submatrix id g * Y = A := by
  rw [← range_le_iff_exists_mul]
  refine ge_of_eq (Submodule.eq_of_le_of_finrank_le ?_ h)
  exact (range_le_iff_exists_mul ..).mpr ⟨_, mul_basisMap A g⟩

section

variable [DecidableEq p]

/-- The skeleton decomposition by a full-rank minor. -/
theorem skeleton (hr : A.rank ≤ Fintype.card p) {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) :
    A.submatrix id g * (A.submatrix f g)⁻¹ * A.submatrix f id = A := by
  obtain ⟨Y, hY⟩ := exists_factor_cols g
    (hr.trans (le_rank_of_submatrix_det_ne_zero (f := f) (g := id) h))
  have e : A.submatrix f id = A.submatrix f g * Y :=
    congrArg (fun M => M.submatrix f id) hY.symm
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul, hY]

end

variable [Fintype m]

theorem factor_rank (A : Matrix m n K) :
    ∃ X : Matrix m (Fin A.rank) K, ∃ Y : Matrix (Fin A.rank) n K, X * Y = A := by
  obtain ⟨f, g, h⟩ := (A.le_rank_iff_minor _).mp le_rfl
  exact ⟨_, _, skeleton (Fintype.card_fin _).ge h⟩

variable {r : ℝ}

theorem LowRank.map (h : LowRank r A) {L : Type*} [Field L] (σ : K →+* L) :
    LowRank r (A.map σ) := by
  simpa only [LowRank, rank_map]

end rank

section minor

variable [Fintype p] [DecidableEq p]

theorem det_minor_update_col [Field K] {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) (j : p) (k : n) :
    (A.submatrix f (Function.update g j k)).det =
      ((A.submatrix f g)⁻¹ * A.submatrix f id) j k * (A.submatrix f g).det := by
  let M := A.submatrix f g
  let Y := M⁻¹ * A.submatrix f id
  have e : M * Y = A.submatrix f id := by
    unfold Y
    rw [← Matrix.mul_assoc, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
  refine Eq.trans ?_ (det_updateCol_sum M j (fun i => Y i k))
  congr 1
  ext x y
  rw [updateCol_apply]
  split
  next hy =>
    subst y
    rw [submatrix_apply, Function.update_self]
    simpa only [mul_apply, mul_comm, smul_eq_mul, submatrix_apply, id_eq] using
      (Matrix.ext_iff.mpr e x k).symm
  next hy =>
    rw [submatrix_apply, Function.update_of_ne hy]; rfl

variable [NormedField K]

variable {f : p → m} {g : p → n}

namespace MaxMinor

theorem transpose (h : MaxMinor A f g) : MaxMinor Aᵀ g f := by
  constructor
  · rw [← transpose_submatrix, det_transpose]
    exact h.ne_zero
  · intro v u
    rw [← transpose_submatrix, ← transpose_submatrix, det_transpose, det_transpose]
    exact h.le u v

theorem inj_rows (h : MaxMinor A f g) : Function.Injective f := by
  intro i j e
  by_contra ne
  exact h.ne_zero (det_zero_of_row_eq ne (by ext; simp only [submatrix_apply, e]))

theorem inj_cols (h : MaxMinor A f g) : Function.Injective g :=
  h.transpose.inj_rows

theorem small_right (h : MaxMinor A f g) :
    MatSmall 0 ((A.submatrix f g)⁻¹ * A.submatrix f id) := by
  intro j k
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h.ne_zero)
  rw [Real.exp_zero, one_mul, ← norm_mul, ← det_minor_update_col h.ne_zero j k]
  exact h.le ..

end MaxMinor

theorem exists_maxMinor [Fintype m] [Fintype n] (hp : Fintype.card p ≤ A.rank) :
    ∃ f : p ↪ m, ∃ g : p ↪ n, MaxMinor A f g := by
  obtain ⟨u, v, h⟩ := A.exists_submatrix_det_ne_zero hp
  have : Nonempty ((p → m) × (p → n)) := ⟨(u, v)⟩
  obtain ⟨⟨f, g⟩, hfg⟩ := Finite.exists_max
    (fun t : (p → m) × (p → n) => ‖(A.submatrix t.1 t.2).det‖)
  have mm : MaxMinor A f g :=
    ⟨norm_pos_iff.mp ((norm_pos_iff.mpr h).trans_le (hfg (u, v))), fun a b => hfg (a, b)⟩
  exact ⟨⟨f, mm.inj_rows⟩, ⟨g, mm.inj_cols⟩, mm⟩

end minor

section

variable [NormedField K] [Fintype m] [Fintype n] [Fintype p] {a r : ℝ}

/-- Choose columns and a coefficient matrix with entries bounded by one.
The coefficient matrix restricts to the identity on the chosen columns. -/
theorem exists_interpolation [DecidableEq p] (hp : Fintype.card p = A.rank) :
    ∃ g : p ↪ n, ∃ Y : Matrix p n K,
      A.submatrix id g * Y = A ∧ MatSmall 0 Y ∧ Y.submatrix id g = 1 := by
  obtain ⟨f, g, mm⟩ := exists_maxMinor hp.le
  refine ⟨g, _, ?_, mm.small_right, ?_⟩
  · rw [← Matrix.mul_assoc, skeleton hp.ge mm.ne_zero]
  · exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr mm.ne_zero)

theorem factor_small (hs : MatSmall a A) (hp : A.rank ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y := by
  obtain ⟨g, Y, e, hY, _⟩ := exists_interpolation (A := A) (Fintype.card_fin _)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le hp)
  exact ⟨_, _, (extend_mul_extend f.injective _ _).trans e,
    (hs.submatrix _ _).extend_cols f.injective, hY.extend_rows f.injective⟩

end

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Loop_Rectify
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correcting the loop gate

Patch both endpoints of the sandwich. Also tune factors of the low
rank correction furnished by the arc property. This gives an
arithmetic matrix approximating the desired model at high with no
rank cost. At other embeddings it costs twice the rank, and we
ensure global house and denominator bounds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

open Topology MatrixApprox

section Tune

variable {U V : Type*} {b e r : ℝ}

lemma lim_mul {W : Type*} [Fintype V] {A : Matrix U V ℂ} {B : Matrix V W ℂ}
    {X : ℕ → Matrix U V ℂ} {Y : ℕ → Matrix V W ℂ}
    (hX : Tendsto X atTop (𝓝 A)) (hY : Tendsto Y atTop (𝓝 B)) :
    Tendsto (fun s => X s * Y s) atTop (𝓝 (A * B)) :=
  by
  rw [tendsto_matrix_iff] at hX hY ⊢
  intro i k
  simp only [Matrix.mul_apply]
  exact tendsto_finset_sum _ (fun j _ => (hX i j).mul (hY j k))

private lemma tuneMat {X : Matrix U V ℂ} (hb : 0 ≤ b) (hX : MatSmall b X) :
    ∃ A : ℕ → Matrix U V qbar, Tendsto (fun s => (A s).map inc) atTop (𝓝 X) ∧
      (∀ s, Paid 0 (A s)) ∧
      ∀ s (σ : qbar →+* ℂ), MatSmall (b + 2) ((A s).map σ) :=
  ⟨fun s => X.map (tuned s),
    tendsto_matrix_iff.mpr (fun u v => tuned_limit (X u v)),
    fun _ => Paid.integral (fun _ _ => tuned_integral ..),
    fun s σ u v => tuned_small s hb (hX u v) σ⟩

variable [Fintype U] [Fintype V]

private lemma tuneRank {X : Matrix U V ℂ} (hb : 1 ≤ b)
    (hU : (Fintype.card U : ℝ) ≤ exp b)
    (hX : MatSmall (3*b) X) (hr : LowRank r X) :
    ∃ A : ℕ → Matrix U V qbar, Tendsto (fun s => (A s).map inc) atTop (𝓝 X) ∧
      ∀ s, Paid 0 (A s) ∧ LowRank r (A s) ∧
        ∀ σ : qbar →+* ℂ, MatSmall (10*b) ((A s).map σ) := by
  obtain ⟨Y,Z,h,hY,hZ⟩ := factor_small (p := Fin X.rank) hX (by simp)
  obtain ⟨D,hD,dD,hD'⟩ := tuneMat (by positivity) hY
  obtain ⟨E,hE,dE,hE'⟩ := tuneMat le_rfl hZ
  have hlog : Real.log (Fintype.card (Fin X.rank)) ≤ b := by
    apply log_card_le (by positivity)
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr X.rank_le_card_height).trans hU
  refine ⟨fun s => D s * E s, ?_, fun s =>
    ⟨((dD s).mul (dE s)).mono (by simp), (LowRank.mul ..).mono (by rwa [Fintype.card_fin]),
    fun σ => ?_⟩⟩
  · simpa only [Matrix.map_mul, h] using lim_mul hD hE
  · rw [Matrix.map_mul]
    exact ((hD' s σ).mul (hE' s σ)).mono (by linarith only [hlog, hb])

/-- Remove the rank error at one embedding. -/
lemma correctRank {X : ℕ → Matrix U V qbar} {C N : Matrix U V ℂ}
    (hb : 1 ≤ b) (he : e ≤ b) (hU : (Fintype.card U : ℝ) ≤ exp b)
    (hX : Tendsto (fun s => (X s).map inc) atTop (𝓝 C))
    (hC : MatSmall b C) (hN : MatSmall b N) (h : Near r e C N) :
    ∃ s, ∃ A : Matrix U V qbar,
      MatSmall (e+1) ((X s + A).map inc - N) ∧ Paid 0 A ∧ LowRank r A ∧
      ∀ σ : qbar →+* ℂ, MatSmall (10*b) (A.map σ) := by
  obtain ⟨R,hr,hE⟩ := h.symm
  have hR : MatSmall (3*b) R := by
    rw [← sub_sub_cancel (N-C) R]
    exact ((hN.sub hC).sub hE).mono
      (by rw [max_self, max_eq_left (by linarith only [he])]; linarith only [hb])
  obtain ⟨A,lim,hA⟩ := tuneRank hb hU hR hr
  obtain ⟨s, hs⟩ := ((hX.add lim).eventually (Metric.ball_mem_nhds _ (Real.exp_pos e))).exists
  rw [dist_eq_norm] at hs
  refine ⟨s, A s, ?_, hA s⟩
  rw [Matrix.map_add _ (map_add inc)]
  have := (MatSmall.of_op hs.le).sub hE
  rwa [max_self, show ∀ Z, Z - (C + R) - (N - C - R) = Z - N by intro Z; abel] at this

end Tune

section Helpers

variable {U V W : Type*} (S : Type*) [DecidableEq S]

lemma paidLast {b : ℝ} {X : Matrix (U × V) (U × V) qbar} (hX : Paid b X) :
    Paid b (onLast S X) := by
  refine hX.transport _ (fun u v => ?_)
  rw [onLast_apply]; split
  · exact Or.inr ⟨_,_,rfl⟩
  · exact Or.inl rfl

lemma paidSides {b : ℝ} {X : Matrix (U × V) (U × W) qbar} (hX : Paid b X) :
    Paid b (onSides S X) := by
  refine hX.transport _ (fun u v => ?_)
  rw [onSides_apply]; split
  · exact Or.inr ⟨_,_,rfl⟩
  · exact Or.inl rfl

lemma smallLast {b : ℝ} {X : Matrix (U × V) (U × V) ℂ} (hX : MatSmall b X) :
    MatSmall b (onLast S X) := by
  intro u v
  rw [onLast_apply]; split
  · exact hX ..
  · rw [norm_zero]; positivity

lemma limLast {X : ℕ → Matrix (U × V) (U × V) ℂ} {Y}
    (h : Tendsto X atTop (𝓝 Y)) :
    Tendsto (fun s => onLast S (X s)) atTop (𝓝 (onLast S Y)) := by
  rw [tendsto_matrix_iff] at h ⊢
  intro u v
  simp only [onLast_apply]
  split
  · exact h ..
  · exact tendsto_const_nhds

lemma op_pay [Fintype U] [Fintype V] {a b c : ℝ} {X : Matrix U V ℂ}
    (hX : MatSmall a X) (hV : (Fintype.card V : ℝ) ≤ exp b) (h : b+a ≤ c) :
    ‖X‖ ≤ exp c :=
  hX.op.trans ((mul_le_mul_of_nonneg_right hV (Real.exp_pos a).le).trans
    (by rwa [←Real.exp_add, Real.exp_le_exp]))

lemma factorsLow {U V : Type} [Fintype U] [Fintype V]
    {X : Matrix U V ℂ} {r : ℝ} (h : LowRank r X) : Factors r X :=
  ⟨Fin X.rank, inferInstance, by rwa [Fintype.card_fin], factor_rank X⟩

end Helpers

/-! ## Rectangular gate on primitive sheets -/

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
variable {L : ℕ} {p : Pace L}

variable {t : Transition ι} {h h' : Hol ι} {w : Poly ι (Clk p Y)}
variable {V c n : ℕ} [NeZero V] {q : ℝ}

lemma patch_sandwich {F : Matrix (Sheet ι V × Fin (M p)) (Sheet ι V × Fin n) qbar}
    (hF : Paid (fee p) F) (a : Patch (jetMat (M p) (run w h'))) (b : Patch (jetMat n (run w h))) :
    Nonempty (Patches (sandwich w h h' F)) := by
  refine ⟨fun s => onLast _ (a.val s) * onSides _ F * onLast _ (b.val s),
    fun s => ?_, ?_, fun s σ => ?_⟩
  · refine (((paidLast _ (a.paid s)).mul (paidSides _ hF)).mul (paidLast _ (b.paid s))).mono ?_
    exact le_of_eq (by ring)
  · simp only [sandwich, Matrix.map_mul, map_onLast]
    exact lim_mul (lim_mul (limLast _ a.limit) tendsto_const_nhds) (limLast _ b.limit)
  · obtain ⟨D,hD,eD⟩ := a.left s (emb σ)
    obtain ⟨E,hE,eE⟩ := b.right s (emb σ)
    exact ⟨D,E,hD,hE, by simp only [dress,sandwich,Matrix.map_mul,map_onLast,eD,eE,
      onLast_mul,Matrix.mul_assoc]⟩

omit [DecidableEq Y] in
lemma Schedule.card (hp : Schedule p ι Y V c q) (hn : n ≤ c * M p) :
    (Fintype.card (Nodes p ι Y V n) : ℝ) ≤ exp (M p) := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (Nat.cast_nonneg _)).trans hp.volume

omit [DecidableEq Y] in
lemma Schedule.card' (hp : Schedule p ι Y V c q) (hn : n ≤ c * M p) :
    (Fintype.card (Nodes p ι Y V n) : ℝ) ≤ exp (fee p) :=
  (hp.card hn).trans (Real.exp_le_exp.mpr hp.m_ok)

private lemma view_sandwich (hp : Schedule p ι Y V c q)
    (hw : Test t.grade (probe p) w) (ht : t.delta = 0)
    (x : Realization t h h' 10 c V (rate L) (M p)) (σ : GQ) (hσ : t.valid σ) :
    Nonempty (View t w c σ ((sandwich w h h' x.F).map (emb σ))) := by
  obtain ⟨g,hg,hs,_,X,hX,hb,hf,hn⟩ :=
    x.model σ (probe_pos p) hp.probe_ok hw hσ hp.fast_enough le_rfl
  refine ⟨X, hX, hs.mono hp.cm_ok, hb.mono hp.cm_ok, ?_, fun h1 => ?_⟩
  · rwa [quota, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  · rw [ht, map_zero, hg h1] at hf
    refine op_pay hf (hp.card (x.ge.trans x.le)) ?_
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) (M p)]

private lemma dressed_low (hp : Schedule p ι Y V c q)
    (hn : n ≤ c * M p) (hm : M p ≤ c * M p)
    {C A : Panel p ι Y V n ℂ} {σ : GQ} (x : View t w c σ C)
    {D E} (hD : Okay D) (hE : Okay E)
    (hA : MatSmall (10 * fee p) A) (hr : LowRank (quota p ι Y V) A) :
    ‖dress D C E + A‖ ≤ exp (cost p) ∧
    ∃ Z, Factors (exp (-200 * R L) * Fintype.card (Nodes p ι Y V (M p))) Z ∧
      ‖dress D C E + A - (dress D x.model E + Z)‖ ≤ noise p := by
  have hf := hp.fee_ge_one
  have hl := smallLast (Sheet ι V) hD.small
  have hk := smallLast (Sheet ι V) hE.small
  have hlog := log_card_le (by positivity) (hp.card' hn)
  have hlog' := log_card_le (by positivity) (hp.card' hm)
  constructor
  · have hs : MatSmall (10 * fee p) (dress D C E) :=
      ((hl.mul x.small).mul hk).mono (by linarith only [hf,hlog,hlog'])
    exact op_pay (hs.add hA) (hp.card' hn)
      (by rw [max_self]; linarith only [hf,hp.covers])
  · obtain ⟨Z,hZ,herr⟩ := (x.near.mul_left hl).mul_right hk
    refine ⟨Z+A, (factorsLow (hZ.add hr)).mono ?_, ?_⟩
    · apply le_trans _ (mul_le_mul_of_nonneg_right hp.rank (Nat.cast_nonneg _))
      exact le_of_eq (by unfold quota; ring)
    · rw [← add_assoc, add_sub_add_right_eq_sub, ← sub_sub]
      apply le_trans _ hp.error
      exact op_pay herr (hp.card' hn) (by linarith only [hf,hlog,hlog'])

private lemma rectify' (hp : Schedule p ι Y V c q)
    (hn : n ≤ c * M p) (hm : M p ≤ n)
    {C : Panel p ι Y V n qbar} (y : Patches C) (h1 : t.valid 1)
    (view : ∀ σ, t.valid σ → Nonempty (View t w c σ (C.map (emb σ)))) :
    Nonempty (Rect t w V c n) := by
  obtain ⟨x⟩ := view 1 h1
  have hf := hp.fee_ge_one
  obtain ⟨s,A,hprec,hpay,hr,hA⟩ := correctRank hf
    (by exact (neg_nonpos.mpr (by positivity)).trans (by positivity))
    (hp.card' (hm.trans hn)) y.limit x.small x.bound x.near
  refine ⟨hm, y.val s + A, ?_, ?_, x.model, x.mem, x.fault rfl, ?_, ?_⟩
  · exact ((y.paid s).add hpay).mono (by linarith only [hf,hp.covers])
  · intro σ hσ
    obtain ⟨x⟩ := view σ hσ
    obtain ⟨D,E,hD,hE,he⟩ := y.dressed s σ
    rw [Matrix.map_add _ (map_add _), he]
    exact (dressed_low hp hn (hm.trans hn) x hD hE (hA _) (hr.map _)).1
  · apply le_trans _ hp.error
    exact op_pay hprec (hp.card' hn) (by linarith only [hf])
  · intro σ hσ
    obtain ⟨x⟩ := view σ hσ
    obtain ⟨D,E,hD,hE,he⟩ := y.dressed s σ
    obtain ⟨Z,hZ,herr⟩ := (dressed_low hp hn (hm.trans hn) x hD hE (hA (emb σ)) (hr.map _)).2
    rw [Matrix.map_add _ (map_add _), he]
    exact ⟨x.model,x.mem,D,E,Z,hD,hE,hZ,herr⟩

theorem rectify [Gauge.ScalarCover.{0}] [NumberField t.K] {b : Y → ℕ}
    (r : Repeat t.grade b)
    (hp : Schedule p ι Y V c (loss t c)) (ht : t.delta = 0) (h1 : t.valid 1)
    (hh : Light t c h) (hh' : Light t c h')
    (x : Realization t h h' 10 c V (rate L) (M p)) :
    Nonempty (Rect t (repTest (aMask p Y) r) V c x.l) := by
  obtain ⟨a⟩ := patchable r hh' hp.toJetPlan (x.ge.trans x.le)
  obtain ⟨b'⟩ := patchable r hh hp.toJetPlan x.le
  have hF : Paid (fee p) x.F := by
    obtain ⟨d,hd,hF⟩ := den_of_height _ ((add_le_add_left x.height 1).trans hp.arc_cost)
    exact ⟨d,hd,fun u v => hF (u,v)⟩
  obtain ⟨y⟩ := patch_sandwich hF a b'
  exact rectify' hp x.le x.ge y h1 (view_sandwich hp (test_repTest r hp.clock) ht x)

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Loop_Inflate
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inl _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inr _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Cmd.run_nil _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.act_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Stage.orient_inclusion _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Stage.place_inclusion _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inflating a loop gate

Pass from the regular sheet register to any free sheet action of the
larger comparison. Also reorder registers, and restrict the buffer
on the input side to the buffer length already present on the output.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

open Curves

/-- Decompose a free action equivariantly as copies. -/
lemma copies {G S : Type} [Group G] [Finite S]
    (f : G →* Equiv.Perm S) (hf : ∀ s, Function.Injective (fun g => f g s)) :
    ∃ (D : Type) (_ : Fintype D) (e : S ≃ G × D), ∀ g s,
      e (f g s) = (g * (e s).1, (e s).2) := by
  let := MulAction.compHom S f
  let D := Quotient (MulAction.orbitRel G S)
  let a := Quotient.mk (MulAction.orbitRel G S)
  let F : G × D → S := fun p => p.1 • p.2.out
  have hF (g : G) (d : D) : a (F (g,d)) = d :=
    Eq.trans (Quotient.sound ⟨g,rfl⟩) d.out_eq
  have hi : Function.Injective F := by
    rintro ⟨g,d⟩ ⟨g',d'⟩ h
    have : d = d' := by rw [← hF g d,h,hF]
    subst d'
    exact Prod.ext (hf d.out h) rfl
  have hs : Function.Surjective F := by
    intro s
    obtain ⟨g,hg⟩ := Quotient.exact (a s).out_eq.symm
    exact ⟨(g,a s),hg⟩
  let e := Equiv.ofBijective F ⟨hi,hs⟩
  refine ⟨D, Fintype.ofFinite D, e.symm, fun g s => ?_⟩
  obtain ⟨⟨u,d⟩,rfl⟩ := e.surjective s
  rw [e.symm_apply_apply, e.symm_apply_eq]
  exact (mul_smul g u d.out).symm

section Cells

variable {G J K L : Type}

lemma cell_tensor (X : Matrix (G × J) (G × J) ℂ) (B : Matrix K L ℂ) (u v : G) (k l) :
    cell (X ⊗ₖ B) u v k l = B k l • X.prodBlock u v :=
  Matrix.ext fun _ _ => mul_comm _ _

variable [Fintype G] [Fintype J] [DecidableEq G]

lemma fiberBlock_left [Fintype K] (X : Matrix ((G × J) × K) ((G × J) × L) ℂ)
    (D : Matrix (J × K) (J × K) ℂ) (u v) :
    fiberBlock (onLast G D * X) u v = D * fiberBlock X u v := by
  ext
  simp [fiberBlock, Matrix.mul_apply, onLast_apply, Fintype.sum_prod_type]

lemma fiberBlock_right [Fintype L] (X : Matrix ((G × J) × K) ((G × J) × L) ℂ)
    (E : Matrix (J × L) (J × L) ℂ) (u v) :
    fiberBlock (X * onLast G E) u v = fiberBlock X u v * E := by
  ext
  simp [fiberBlock, Matrix.mul_apply, onLast_apply, Fintype.sum_prod_type]

end Cells

variable {ι Y S D : Type} [Fintype ι] [DecidableEq ι]
variable {L V n : ℕ} {p : Pace L}

variable (e : S ≃ Sheet ι V × D) [DecidableEq D]

section Inflate
variable {R : Type} [CommRing R]

lemma spread_apply (X : Panel p ι Y V (M p) R) (x y : State p Y S) :
    spread e X x y =
      if (e x.2.1).2 = (e y.2.1).2 then
        X (((e x.2.1).1, x.1), x.2.2) (((e y.2.1).1, y.1), y.2.2)
      else 0 := by
  simp [spread, one_apply, rearrange]

lemma spread_sub (X Y' : Panel p ι Y V (M p) R) :
    spread e (X - Y') = spread e X - spread e Y' := by
  ext; simp only [Matrix.sub_apply,spread_apply]; split <;> simp

variable (hn : M p ≤ n)

lemma inflate_sub (X Y' : Panel p ι Y V n R) :
    inflate e hn (X - Y') = inflate e hn X - inflate e hn Y' :=
  spread_sub ..

lemma inflate_add (X Y' : Panel p ι Y V n R) :
    inflate e hn (X + Y') = inflate e hn X + inflate e hn Y' := by
  rw [← sub_eq_iff_eq_add, ← inflate_sub, add_sub_cancel_right]

lemma map_inflate {T : Type} [CommRing T] (X : Panel p ι Y V n R) (σ : R →+* T) :
    (inflate e hn X).map σ = inflate e hn (X.map σ) := by
  ext; simp [inflate, spread_apply, apply_ite σ]

lemma cut_inflate (X : Panel p ι Y V n ℂ) (u v) :
    cut (inflate e hn X) u v =
      if (e u.1).2 = (e v.1).2 then
        cell X (e u.1).1 (e v.1).1 u.2 (Fin.castLE hn v.2)
      else 0 := by
  ext; simp only [cut_apply,inflate,spread_apply]
  split <;> rfl

lemma paid_inflate {X : Panel p ι Y V n qbar} {a} (h : Paid a X) :
    Paid a (inflate e hn X) := by
  refine h.transport _ (fun x y => ?_)
  rw [inflate, spread_apply]
  split
  · exact Or.inr ⟨_,_,rfl⟩
  · exact Or.inl rfl

variable [NeZero V] [Fintype Y]

lemma inflate_eq [DecidableEq Y] (X : Panel p ι Y V n ℂ) :
    inflate e hn X = spread e (Continuation.cut 0 X) := by
  unfold inflate
  congr 1
  ext x y
  rw [Continuation.cut, Matrix.mul_apply, Finset.sum_eq_single_of_mem
    (y.1, Fin.castLE hn y.2) (Finset.mem_univ _)]
  · simp [translateMat_zero_apply,Prod.map]
  · intro z _ hz
    rw [kroneckerMap_apply, translateMat_zero_apply, one_apply]
    split
    · rw [ite_eq_right, mul_zero,mul_zero]
      exact fun h => hz (Prod.ext ‹_› (Fin.ext h))
    · rw [zero_mul, mul_zero]

variable [Fintype S] [Fintype D]

lemma norm_spread_le (X : Panel p ι Y V (M p) ℂ) : ‖spread e X‖ ≤ ‖X‖ := by
  rw [spread, opNorm_submatrix_equiv]
  exact (opNorm_kronecker_le ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) opNorm_one_le)

lemma norm_inflate_le (X : Panel p ι Y V n ℂ) : ‖inflate e hn X‖ ≤ ‖X‖ :=
  (norm_spread_le ..).trans (opNorm_submatrix_le _ _
    (Function.injective_id.prodMap (Fin.castLE_injective hn)))

lemma rank_inflate {X : Panel p ι Y V n R} {r}
    (h : Factors (r * Fintype.card (Nodes p ι Y V (M p))) X) :
    Factors (r * Fintype.card (State p Y S)) (inflate e hn X) := by
  rw [Fintype.card_congr (rearrange p Y e), Fintype.card_prod, Nat.cast_mul, ←mul_assoc]
  exact ((h.submatrix ..).kronecker (Factors.rows _)).submatrix ..

end Inflate

variable [NeZero V] [Fintype Y] [DecidableEq Y]
variable {K : Type} [Field K] [NumberField K] {A : Arm K ι} {B : Arm K Y}
variable (i : RootI K) (v : InfinitePlace K) (g : GL ι ℤ) (r : ArmRepeat A B)
variable {f : GL Y (ZMod V) →* Equiv.Perm S}

local notation "τ" => A.transition i v g
local notation "w" => repTest (aMask p Y) r.toRepeat

private lemma run_lift (σ : GQ) (z : GL ι ℤ) :
    run w ((τ).dR σ z) = action B (i.move v (emb σ)) p (r.liftGL z) := by
  rw [run_repTest, Arm.transition_dR, r.lift_cmp, r.lift_map]
  rfl

private lemma lift_step (σ : GQ) (z : GL ι ℤ) :
    r.liftGL ((τ).step σ V z) = step B v V (emb σ) (r.liftGL z) := by
  apply Units.ext
  rw [Repeat.coe_liftGL, Arm.transition_step, r.lift_orient, r.lift_map, step_val]
  rfl

private lemma lift_allowed {σ : GQ} {z : GL ι ℤ} {a : ℕ} (ha : 1 ≤ a)
    (hz : z ∈ (τ).moves σ) (hb : IsSmall a z) : Allowed B a (r.liftGL z) := by
  refine ⟨r.lift_tri (A.loop_tri hz), fun x y => ?_⟩
  rw [Repeat.coe_liftGL]
  rcases r.entry x y with h|⟨u,s,h⟩
  · rw [h,one_apply]
    split
    · exact ha
    · exact Nat.zero_le _
  · rw [h]
    exact hb (false,u,s)

variable (he : ∀ u s, e (f (r.liftGL u) s) = (u * (e s).1, (e s).2))
include he

omit [DecidableEq D] in
private lemma lift_move_iff (σ : GQ) (z : GL ι ℤ) (s t) :
    s = f (step B v V (emb σ) (r.liftGL z)) t ↔
      (e s).1 = (τ).step σ V z * (e t).1 ∧ (e s).2 = (e t).2 := by
  rw [← e.injective.eq_iff, ← lift_step i v g r, he, Prod.ext_iff]

omit [DecidableEq D] in
private lemma mem_cell {σ : GQ} {c : ℕ}
    {X : Panel p ι Y V n ℂ} (hX : X ∈ Menu τ w V c n σ)
    {s t} (h : (e s).2 = (e t).2) (k l) :
    cell X (e s).1 (e t).1 k l ∈
      Submodule.span ℂ {M | ∃ z, Allowed B (cap L c) z ∧ s = f (step B v V (emb σ) z) t ∧
        M = action B (i.move v (emb σ)) p z} := by
  induction hX using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => exact Submodule.smul_mem _ _ ha
  | mem X hm =>
    rcases hm with ⟨_, ⟨z, ⟨hz,hb⟩, rfl⟩, Z, rfl⟩
    rw [cell_tensor]
    apply Submodule.smul_mem
    by_cases hs : (e s).1 = (τ).step σ V z * (e t).1
    · refine Submodule.subset_span ⟨_, lift_allowed i v g r (cap_pos ..) hz hb,
        (lift_move_iff e i v g r he ..).mpr ⟨hs,h⟩, ?_⟩
      ext
      simp only [prodBlock_apply,simultaneous,of_apply,ite_eq_left hs,run_lift]
    · have : (simultaneous τ σ V w z).prodBlock (e s).1 (e t).1 = 0 := by
        ext
        simp [simultaneous,hs]
      rw [this]
      exact Submodule.zero_mem _

variable {c : ℕ}

private lemma mem_high (hn : M p ≤ n)
    {X : Panel p ι Y V n ℂ} (hX : X ∈ Menu τ w V c n 1) (s t) :
    cut (inflate e hn X) s t ∈ highSpace B v p f (cap L c) s.1 t.1 := by
  rw [cut_inflate]
  split
  next h =>
    simpa only [highSpace,emb_one,step_high,RootI.move_algebraMap] using
      mem_cell e i v g r he hX h s.2 (Fin.castLE hn t.2)
  next => exact Submodule.zero_mem _

private lemma mem_low (hn : M p ≤ n)
    {X : Panel p ι Y V n ℂ} {σ : GQ} (hX : X ∈ Menu τ w V c n σ)
    {P Q} (hP : Okay P) (hQ : Okay Q) (s t) :
    cut (inflate e hn (dress P X Q)) s t ∈ lowSpace i B v p f (cap L c) (emb σ) s.1 t.1 := by
  rw [cut_inflate]
  split
  case isFalse => exact Submodule.zero_mem _
  rename_i h
  rw [cell,dress,fiberBlock_right,fiberBlock_left,cut_mul]
  refine Submodule.sum_mem _ (fun l _ => ?_)
  rw [cut_mul,Matrix.sum_mul]
  refine Submodule.sum_mem _ (fun k _ => ?_)
  rw [←cell]
  have hc := mem_cell e i v g r he hX h k l
  generalize cell X (e s.1).1 (e t.1).1 k l = Z at hc ⊢
  induction hc using Submodule.span_induction with
  | zero => rw [mul_zero,zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [mul_add,add_mul]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [mul_smul_comm,smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
  | mem _ hm =>
    rcases hm with ⟨z,hz,hz',rfl⟩
    exact Submodule.subset_span ⟨z, hz, hz', _, _, hP.filtered .., hQ.filtered .., rfl⟩

variable [DecidableEq S]

private lemma spread_target :
    spread e (simultaneous τ 1 V w g ⊗ₖ (1 : Matrix (Fin (M p)) (Fin (M p)) ℂ)) =
      target B v p f (r.liftGL g) := by
  ext ⟨x,s,k⟩ ⟨y,t,l⟩
  have hm := lift_move_iff e i v g r he 1 g s t
  rw [emb_one,step_high] at hm
  simp only [spread_apply,target,kroneckerMap_apply,of_apply,hm,simultaneous,
    run_lift,emb_one,RootI.move_algebraMap]
  split_ifs <;> simp_all

omit he in
lemma all_house {U W : Type} [Fintype U] [Fintype W]
    {X : Matrix U W qbar} {b : ℝ}
    (h : ∀ σ : qbar →+* ℂ, RootI.Good σ → ‖X.map σ‖ ≤ b) (σ : qbar →+* ℂ) :
    ‖X.map σ‖ ≤ b := by
  by_cases hσ : RootI.Good σ
  · exact h σ hσ
  · apply le_trans _ (h _ (RootI.good_conj hσ))
    apply opNorm_mono
    simp

variable [Fintype S]

private lemma gate_of_copies [Fintype D] (x : Rect τ w V c n) :
    Nonempty (Gate i B v p f (r.liftGL g) (cap L c)) := by
  refine ⟨inflate e x.ge x.mat, paid_inflate e x.ge x.paid, ?_,
    inflate e x.ge x.model, mem_high e i v g r he x.ge x.high, ?_, ?_, ?_⟩
  · refine all_house (fun σ hσ => ?_)
    rw [map_inflate]
    exact (norm_inflate_le ..).trans (x.house (galOfEmbedding σ) hσ)
  · rw [inflate_eq, ← spread_target e i v g r he, ←spread_sub]
    exact (norm_spread_le ..).trans x.fault
  · rw [map_inflate, ← inflate_sub]
    exact (norm_inflate_le ..).trans x.precise
  · intro σ hσ
    obtain ⟨X,hX,P,Q,Z,hP,hQ,hZ,herr⟩ := x.low (galOfEmbedding σ) hσ
    refine ⟨_, _, mem_low e i v g r he x.ge hX hP hQ, rank_inflate e x.ge hZ, ?_⟩
    rw [map_inflate, ← inflate_add, ← inflate_sub]
    exact (norm_inflate_le ..).trans herr

omit he in
theorem gate_of_rect (hf : ∀ s, Function.Injective (fun z => f z s))
    (x : Rect τ w V c n) :
    Nonempty (Gate i B v p f (r.liftGL g) (cap L c)) := by
  obtain ⟨D', _, e', he'⟩ := copies (f.comp r.liftGL)
    (fun s => (hf s).comp r.liftGL_injective)
  classical
  exact gate_of_copies e' i v g r he' x

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Loop_Proof
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arc primitives yield loop gates

Collect the loop gate proof:

* `Parameters`: put the schedules in the later pace regime.
* `Representation`: the relevant polynomial clock representations.
* `Endpoint`: right and left patches for endpoint jets.
* `Rectify`: correct to obtain high precision and at every conjugate
  costs and low-rank structure.
* `Inflate`: repeated action also on auxiliary sheet labels, and
  restriction to equal input/output sizes.

Input `ScalarCover` supplies small algebraic denominators.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm


private lemma ev_uniform {α : Type*} {l : Filter α} {V₀ : ℕ}
    {P : α → (V : ℕ) → [NeZero V] → Prop}
    (h : ∀ (V : ℕ) [NeZero V], 2 ≤ V → V ≤ V₀ → ∀ᶠ a in l, P a V) :
    ∀ᶠ a in l, ∀ (V : ℕ) [NeZero V], 2 ≤ V → V ≤ V₀ → P a V := by
  let s := Set.Icc 2 V₀
  let nz (v : s) : NeZero v.val := ⟨ne_of_gt (lt_of_lt_of_le (by decide) v.property.1)⟩
  filter_upwards [eventually_all.mpr (fun v : s => @h v (nz v) v.property.1 v.property.2)] with a ha
  exact fun V _ hV h₀ => ha ⟨V,hV,h₀⟩

theorem ArcLeGate.assemblyStep [Gauge.ScalarCover.{0}] : ArcLeGate := by
  intro K _ _ i ι _ _ A hA v g hg Y _ _ B r
  let t := A.transition i v g
  have harc : Arc.Available t False := hA hg
  obtain ⟨c,h,h',hc,hh,hh',arc⟩ := harc 10
  refine ⟨1000 * c, ?_⟩
  filter_upwards [scheduled ι Y hc (loss_nonneg t c)] with L hL
  apply ev_uniform
  intro V _ hV h₀
  obtain ⟨b,_,hb⟩ := arc hV hL.1
  filter_upwards [hL.2 V h₀, (tendsto_M L).eventually_ge_atTop b] with p hp hm
  intro S _ _ f hf
  obtain ⟨x⟩ := hb ((Nat.le_mul_of_pos_right _ (probe_pos p)).trans hp.probe_ok) hm
  obtain ⟨y⟩ := rectify r.toRepeat hp rfl RootI.good_algebraMap hh hh' x
  rw [← cap_eq]
  exact gate_of_rect i v g r hf y

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Projective_Integer
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer and projective formulations over ℚ

As in paper 6 §fields. We first work with the absolute values of local form
evaluations; normalization only involves these real numbers. Then we bridge
the chosen conventions for marking places.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Real qMarks
open scoped Classical

variable {d : Type} [Fintype d]

variable {S : Marks ℚ} {m : S → (d → ℚ) → d → ℝ}

lemma normalizedProduct_eq (x : d → ℚ) :
    normalizedProduct m x =
    (∏ v, ∏ i, m v x i) / (∏ v : S, supNormAt v.val x) ^ Fintype.card d := by
  simp [normalizedProduct, Finset.prod_div_distrib, Finset.prod_pow]

lemma IntegerConclusion.of_projective (hd : 2 ≤ Fintype.card d) (h : ProductConclusion S m) :
    IntegerConclusion (raw m) := by
  intro ε hε
  obtain ⟨U,hU,cov⟩ := h (ε/2) (by positivity)
  have hf := (isCompact_closedBall (0 : d → ℤ) 1).finite_of_discrete
  let line (x : d → ℤ) := Submodule.span ℚ {fun i => (x i : ℚ)}
  refine ⟨U ∪ hf.toFinset.image line, ?_, ?_⟩
  · intro W hW
    obtain hW|hW := Finset.mem_union.mp hW
    · exact hU W hW
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hW
    intro he
    have hh := finrank_span_le_card (R := ℚ) {fun i => (x i : ℚ)}
    rw [show Submodule.span ℚ _ = ⊤ from he] at hh
    simp at hh
    omega
  intro x hx hi
  rcases le_or_gt ‖x‖ 1 with hsmall|hlarge
  · refine ⟨line x, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_),
      Submodule.subset_span rfl⟩
    simpa using hsmall
  have ha := exp_projHt_le_prod S hx
  have hb := ha.trans (prod_supNormAt_le_norm S x)
  refine (cov _ (castVec_ne_zero hx) ?_).imp
    (fun W hh => ⟨Finset.mem_union_left _ hh.1, hh.2⟩)
  rw [normalizedProduct_eq, div_lt_iff₀ (pow_pos ((exp_pos _).trans_le ha) _)]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le ha _) (exp_pos _).le)
  have hh : ‖x‖ ^ (-ε) < ‖x‖ ^ (-(ε/2)) :=
    rpow_lt_rpow_of_exponent_lt hlarge (by linarith)
  refine ((hi.trans_lt hh).trans_le
    (rpow_le_rpow_of_nonpos (exp_pos _) hb (by linarith))).trans_eq ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_mul]
  congr 1
  ring

lemma ProductConclusion.of_integer
    (hscale : ∀ v (a : ℚ) x i, m v (a • x) i = v.val.abv a * m v x i)
    (h : IntegerConclusion (raw m)) : ProductConclusion S m := by
  intro ε hε
  obtain ⟨U,hU,cov⟩ := h ε hε
  refine ⟨U,hU,?_⟩
  intro x hx hi
  obtain ⟨a,y,rfl,hg⟩ := exists_primitive_repr hx
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (by simp [← Pi.zero_def])
  refine (cov y hy ?_).imp (fun W hh => ⟨hh.1, W.smul_mem _ hh.2⟩)
  have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have he (z : d → ℚ) : normalizedProduct m (a • z) = normalizedProduct m z := by
    unfold normalizedProduct
    exact Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun _ _ => by
      rw [hscale, supNormAt_smul, mul_div_mul_left _ _ (v.val.abv.pos ha).ne']
  rw [he, normalizedProduct_eq, S.prod (fun v => supNormAt v.val _),
    projHt_smul ha, projHt_gcd hg] at hi
  simp only [Fintype.prod_unique, supNormAt_finite_gcd _ hg, Finset.prod_const_one,
    supNormAt_inf_intCast, mul_one] at hi
  rw [div_lt_iff₀ (pow_pos hnorm _)] at hi
  apply hi.le.trans
  rw [rpow_def_of_pos hnorm, ← exp_log hnorm, ← exp_nat_mul, ← exp_add]
  exact le_of_eq (by simp <;> ring_nf)

section Rows
variable {F G : Type} [NormedField F] [NormedField G]

variable {E : Set F} {D : Set G} {val : (d → ℚ) → d → ℝ}

lemma QR.map (f : F →+* G) (hf : ∀ x, ‖f x‖ = ‖x‖) (hD : Set.MapsTo f E D)
    (h : QR E val) : QR D val := by
  obtain ⟨M,hli,hm,rfl⟩ := h
  refine ⟨M.map f, ?_, fun i j => hD (hm i j), ?_⟩
  · rw [Matrix.linearIndependent_rows_iff_isUnit] at hli ⊢
    exact hli.map f.mapMatrix
  · funext x i
    rw [← hf, f.map_mulVec]
    simp [Function.comp_def]

lemma QR.iff_equiv (e : F ≃+* G) (hf : ∀ x, ‖e x‖ = ‖x‖) (hD : ∀ x, x ∈ E ↔ e x ∈ D) :
    QR E val ↔ QR D val :=
  ⟨QR.map e.toRingHom hf (fun x => (hD x).mp),
   QR.map e.symm.toRingHom (by
      intro y
      change ‖e.symm y‖ = _
      rw [← hf, RingEquiv.apply_symm_apply])
     (fun y hy => (hD (e.symm y)).mpr (by simpa))⟩

lemma QR.scale [CharZero F] (h : QR E val) (a : ℚ) (x : d → ℚ) (i : d) :
    val (a • x) i = ‖(a : F)‖ * val x i := by
  obtain ⟨M,_,_,rfl⟩ := h
  dsimp only
  rw [show (fun j => ((a • x) j : F)) = (a : F) • (fun j => (x j : F)) by ext; simp,
    Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul]

end Rows

attribute [local instance 2000] Place.instAlgebraCompletion

lemma joint_iff (C : LocalCoeff S) :
    JointSubspace S C ↔ ∀ (d : Type) [Fintype d], 2 ≤ Fintype.card d →
      ∀ m : S → (d → ℚ) → d → ℝ,
        (∀ v, QR (C v : Set v.val.Completion) (m v)) → IntegerConclusion (raw m) := by
  constructor
  · intro h d _ hd m hm
    choose M hli hM he using hm
    apply IntegerConclusion.of_projective hd
    rw [funext he]
    exact h d hd M hli hM
  · intro h d _ hd M hli hM
    let m v (x : d → ℚ) i := ‖(M v).mulVec (fun j => (x j : v.val.Completion)) i‖
    have hm v : QR (C v : Set v.val.Completion) (m v) := ⟨M v,hli v,hM v,rfl⟩
    change ProductConclusion S m
    refine ProductConclusion.of_integer ?_ (h d hd m hm)
    intro v a x i
    rw [(hm v).scale]
    exact congrArg (· * _) (v.val.norm_algebraMap a)

variable {s : Finset Nat.Primes}
attribute [local instance] Arith.primes_fact

section
variable {F : Type} [NormedField F] [CharZero F] {P : s → Type}
  [∀ p, NormedField (P p)] [∀ p, CharZero (P p)]

omit [CharZero F] [∀ p, CharZero (P p)] in
lemma raw_eq (a : Matrix d d F) (b : ∀ p, Matrix d d (P p))
    (m : qMarks s → (d → ℚ) → d → ℝ)
    (ha : m (arch s) = fun x i => ‖a.mulVec (fun j => (x j : F)) i‖)
    (hb : ∀ p, m (fin p) = fun x i => ‖(b p).mulVec (fun j => (x j : P p)) i‖) :
    raw m = fun x =>
      (∏ i, ‖a.mulVec (fun j => x j) i‖) *
      (∏ p, ∏ i, ‖(b p).mulVec (fun j => x j) i‖) := by
  funext x
  rw [raw, qMarks.prod]
  simp [ha, hb]

lemma integer_iff (E : IntermediateField ℚ F) (D : ∀ p, IntermediateField ℚ (P p)) :
    IntegerProduct s E D ↔ ∀ (d : Type) [Fintype d], 2 ≤ Fintype.card d →
      ∀ m : qMarks s → (d → ℚ) → d → ℝ,
        QR (E : Set F) (m (arch s)) → (∀ p, QR (D p : Set (P p)) (m (fin p))) →
        IntegerConclusion (raw m) := by
  constructor
  · rintro h d _ hd m ⟨a,hli,ha,ea⟩ hp
    choose b hli' hb eb using hp
    rw [raw_eq a b m ea eb]
    exact h d hd a b hli hli' ha hb
  · intro h d _ hd a b hli hli' ha hb
    let m : qMarks s → (d → ℚ) → d → ℝ :=
      qMarks.elim (fun x i => ‖a.mulVec (fun j => (x j : F)) i‖)
        (fun p x i => ‖(b p).mulVec (fun j => (x j : P p)) i‖)
    have hm := h d hd m ⟨a,hli,ha, by simp [m]⟩
      (fun p => ⟨b p,hli' p,hb p, by simp [m]⟩)
    rw [raw_eq a b m (by simp [m]) (fun _ => by simp [m])] at hm
    exact hm

end

lemma coeff_qr (E : IntermediateField ℚ ℝ) (D : ∀ p : s, IntermediateField ℚ ℚ_[p.val.val])
    (m : qMarks s → (d → ℚ) → d → ℝ) :
    (∀ v, QR (coeff E D v : Set v.val.Completion) (m v)) ↔
      QR (E : Set ℝ) (m (arch s)) ∧ (∀ p, QR (D p : Set ℚ_[p.val.val]) (m (fin p))) := by
  have a : QR (coeff E D (arch s) : Set _) (m (arch s)) ↔ QR (E : Set ℝ) (m (arch s)) :=
    QR.iff_equiv (archEquiv s).toRingEquiv (fun _ => norm_archEquiv _)
      (by rw [coeff_arch]; exact fun _ => Iff.rfl)
  have b p : QR (coeff E D (fin p) : Set _) (m (fin p)) ↔ QR (D p : Set _) (m (fin p)) :=
    QR.iff_equiv (finEquiv p).toRingEquiv (fun _ => norm_finEquiv _ _)
      (by rw [coeff_fin]; exact fun _ => Iff.rfl)
  exact ⟨fun h => ⟨a.mp (h _), fun p => (b p).mp (h _)⟩,
    fun h => qMarks.elim (a.mpr h.1) (fun p => (b p).mpr (h.2 p))⟩

theorem IntegerEquivalence.assemblyStep : IntegerEquivalence := by
  intro s E D
  rw [integer_iff, joint_iff]
  simp only [coeff_qr, and_imp]

lemma integer_of_projective (E : IntermediateField ℚ ℂ)
    (h : ProjectiveAt (qMarks s) E) :
    IntegerProduct s E (P := fun p => PadicAlgCl p.val.val)
      (fun _ => algebraicClosure ℚ _) := by
  rw [integer_iff]
  intro d _ hd m ha hb
  apply IntegerConclusion.of_projective hd
  have hm : ∀ v : qMarks s,
      QR (coeffFieldAt E v.val.base : Set (closureAt v.val.base)) (m v) := by
    refine qMarks.elim ha ?_
    intro p
    rw [fin_val, Place.base_fin, qFinPlace_resPrime]
    exact hb p
  choose M hli hM he using hm
  rw [funext he]
  exact h d hd (fun _ => Rat.castHom _) (by
    intro v x
    have hpos : 0 < Nat.card {σ : ℚ →+* closureAt v.val.base //
        Emb.place ⟨_,σ⟩ = v.val} := by rw [Emb.card_place_fiber]; exact v.val.deg_pos
    obtain ⟨⟨σ,hσ⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    rw [Subsingleton.elim (Rat.castHom _) σ]
    let w : Emb ℚ := ⟨_,σ⟩
    exact (w.norm_hom x).trans (by rw [← w.place_abv, show w.place = _ from hσ])) M hli hM

theorem IntegerProduct.transfer
    {A B : Type} [NormedField A] [CharZero A] [NormedField B] [CharZero B]
    {E : IntermediateField ℚ A} {F : IntermediateField ℚ B}
    {P Q : s → Type}
    [∀ p, NormedField (P p)] [∀ p, CharZero (P p)] [∀ p, NormedField (Q p)] [∀ p, CharZero (Q p)]
    {D : ∀ p, IntermediateField ℚ (P p)} {C : ∀ p, IntermediateField ℚ (Q p)}
    (h : IntegerProduct s F C)
    (a : A →+* B) (ha : ∀ x, ‖a x‖ = ‖x‖) (hE : ∀ x ∈ E, a x ∈ F)
    (b : ∀ p, P p →+* Q p) (hb : ∀ p x, ‖b p x‖ = ‖x‖) (hD : ∀ p x, x ∈ D p → b p x ∈ C p) :
    IntegerProduct s E D := by
  rw [integer_iff] at h ⊢
  exact fun d _ hd m h₁ h₂ => h d hd m
    (h₁.map a ha (fun _ => hE _)) (fun p => (h₂ p).map (b p) (hb p) (fun _ => hD p _))

theorem IntegerTheorem.assemblyStep (h : ProjectiveTheorem) : IntegerTheorem :=
  fun _ => integer_of_projective _ (h ℚ _)

theorem RPInteger.assemblyStep (h : IntegerTheorem) : RPInteger :=
  fun s => IntegerProduct.transfer (h s)
    (algebraMap ℝ ℂ) (norm_algebraMap' _) (fun _ hx => hx)
    (fun _ => algebraMap _ _) (fun _ => norm_algebraMap' _)
    (fun p _ hx => mem_algebraicClosure_iff.mpr ((mem_algebraicClosure_iff.mp hx).algHom
      (algebraMap ℚ_[p.val.val] (PadicAlgCl p.val.val)).toRatAlgHom))

theorem IQReal.assemblyStep (h : RPInteger) : IQReal :=
  IntegerProduct.transfer (h ∅) (RingHom.id _) (fun _ => rfl) (fun _ hx => hx)
    (fun p => False.elim ((Finset.notMem_empty _) p.property))
    (fun p => False.elim ((Finset.notMem_empty _) p.property))
    (fun p => False.elim ((Finset.notMem_empty _) p.property))

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Projective_Descent
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.IntermediateField.instIsAlgClosedSubtypeMemAcl _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.localMean_const _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qFinPlace_resPrime _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descent for the subspace theorem

* Transport projective product results along field extensions.
* It suffices to work with the joint subspace property over arbitrarily
  large Galois number fields containing i, provided we can capture any given
  archimedean coefficient over large enough choices of field. We formulate
  this capture hypothesis as eventual membership in prescribed coefficient
  fields. See `descent`. Compare cor:extension of paper 6.
* Also record some details on models of algebraic closures of completions
  and compatibility with coefficients lying in the completion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
namespace Descent

open Arith NumberField Filter
open scoped Classical

attribute [local instance] primes_fact

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable {d : Type} [Fintype d]

/-! ## Clarifications on the product statements -/

/-- In particular, when considering matrices with entries in a coefficient
subfield, it makes no difference to test linear independence over that
subfield or over the ambient field. -/
lemma map_li_iff {k l : Type*} [Field k] [Field l] (M : Matrix d d k) (f : k →+* l) :
    LinearIndependent l (M.map f).row ↔ LinearIndependent k M.row := by
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.linearIndependent_rows_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  rw [isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  change (f.mapMatrix M).det ≠ 0 ↔ _
  rw [← f.map_det, map_ne_zero_iff f f.injective]

variable {P : IntermediateField ℚ ℂ} (hP : qbar ≤ P)

/-! ## Local lifts -/

omit [NumberField K] in
lemma eq_or_conj (σ τ : K →+* ℂ) (h : ∀ x, ‖σ x‖ = ‖τ x‖) :
    σ = τ ∨ ComplexEmbedding.conjugate σ = τ :=
  InfinitePlace.mk_eq_iff.mp (InfinitePlace.ext _ _ h)

/-- Extend the embedding representing the restriction of w, to a norm-preserving
embedding of w's completion. -/
lemma lift (j : F →+* K) (w : Place K) {b : Option Nat.Primes} (hb : w.base = b)
    (σ : F →+* closureAt b) (hσ : ∀ x, ‖σ x‖ = w.abv (j x)) :
    ∃ τ : w.Completion →+* closureAt b, (∀ x, ‖τ x‖ = ‖x‖) ∧
      (∀ x, τ (algebraMap K _ (j x)) = σ x) := by
  subst b
  cases w with
  | inf v =>
    let τ := Place.Infinity.embedding v
    let σ₀ := τ.comp ((algebraMap K _).comp j)
    have hτ : ∀ x, ‖τ x‖ = ‖x‖ := Place.Infinity.norm_embedding v
    change F →+* ℂ at σ
    change ∀ x, ‖σ x‖ = _ at hσ
    rcases eq_or_conj σ₀ σ (by simp [hσ, σ₀, hτ]) with h|h
    · exact ⟨τ, hτ, RingHom.congr_fun h⟩
    · refine ⟨ComplexEmbedding.conjugate τ, ?_, RingHom.congr_fun h⟩
      intro x
      change ‖ComplexEmbedding.conjugate τ x‖ = _
      rw [ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj, hτ]
  | fin v =>
    let p := v.resPrime.val
    let w : PPlace K p := ⟨v,rfl⟩
    change F →+* PadicAlgCl p at σ
    have h₀ : PPlace.ofHom p (w.embedding.comp j) = PPlace.ofHom p σ :=
      (PPlace.ofHom_eq_iff ..).mpr fun x => by
        rw [RingHom.comp_apply, w.norm_embedding, PPlace.abv_ofHom]
        exact (hσ x).symm
    obtain ⟨g,hg⟩ := (PPlace.ofHom_eq_iff_exists_aut ..).mp h₀
    let τ := g.toAlgHom.comp (w.extension w.embedding w.ofHom_embedding)
    refine ⟨τ.toRingHom, w.norm_algHom τ, fun x => ?_⟩
    change g (w.extension _ _ (algebraMap K w.place.Completion (j x))) = _
    rw [PPlace.extension_apply]
    exact hg x

/-! ## Global descent along a field extension -/

variable (j : F →+* K) (S : Marks F)

lemma sum_weight_above (v : S) :
    (∑ w : above j S with below j S w = v, w.val.weight) = v.val.weight := by
  rw [Finset.sum_filter, ← Place.sum_weight_comap j v.val]
  rw [← finsum_eq_sum_of_fintype]
  let f (w : Place K) := if Place.comap j w = v.val then w.weight else 0
  have h := finsum_subtype_eq_finsum_cond (f := f) (· ∈ above j S)
  convert h using 1
  · apply finsum_congr
    intro w
    simp only [f, Subtype.ext_iff, below]
  · apply finsum_congr
    intro w
    by_cases hw : w ∈ above j S
    · simp [hw, f]
    · have : Place.comap j w ≠ v.val :=
        fun he => hw ((mem_above ..).mpr (he.symm ▸ v.property))
      simp [hw, this]

lemma normalizedProduct_above
    {m : S → (d → F) → d → ℝ}
    {n : above j S → (d → K) → d → ℝ}
    (hm : ∀ v x i, 0 ≤ m v x i)
    (h : ∀ w x i, n w (fun k => j (x k)) i = m (below j S w) x i)
    (x : d → F) :
    normalizedProduct n (fun k => j (x k)) = normalizedProduct m x := by
  unfold normalizedProduct
  rw [← Finset.prod_fiberwise _ (below j S)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← sum_weight_above j S v, Real.rpow_sum_of_nonneg
    (div_nonneg (hm ..) (supNormAt_nonneg ..)) (fun w _ => w.val.weight_pos.le)]
  refine Finset.prod_congr rfl fun w hw => ?_
  obtain ⟨_,rfl⟩ := Finset.mem_filter.mp hw
  rw [h, supNormAt_map]
  rfl

lemma of_above {m : S → (d → F) → d → ℝ}
    {n : above j S → (d → K) → d → ℝ}
    (hm : ∀ v x i, 0 ≤ m v x i)
    (h : ∀ w x i, n w (fun k => j (x k)) i = m (below j S w) x i)
    (hn : ProductConclusion (above j S) n) : ProductConclusion S m := by
  intro ε hε
  obtain ⟨U,hU,hsol⟩ := hn ε hε
  let J : (d → F) →ₛₗ[j] (d → K) :=
    { toFun := fun x i => j (x i)
      map_add' := fun _ _ => funext fun _ => map_add j _ _
      map_smul' := fun _ _ => funext fun _ => map_mul j _ _ }
  refine ⟨U.image (Submodule.comap J), ?_, ?_⟩
  · intro W hW
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hW
    intro e
    apply hU V hV
    apply top_unique
    rw [← (Pi.basisFun K d).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have : Pi.basisFun F d i ∈ V.comap J := e.symm ▸ Submodule.mem_top
    rw [Submodule.mem_comap] at this
    have hJ : J (Pi.basisFun F d i) = Pi.basisFun K d i := by
      ext k
      change j _ = _
      by_cases hki : k = i <;> simp [hki]
    rwa [hJ] at this
  intro x hx hi
  have hx' : (fun k => j (x k)) ≠ 0 :=
    fun r => hx (funext fun k => (map_eq_zero j).mp (congrFun r k))
  rw [← normalizedProduct_above j S hm h, ← projHt_map j] at hi
  obtain ⟨V,hV,hxV⟩ := hsol _ hx' hi
  exact ⟨_, Finset.mem_image_of_mem _ hV, hxV⟩

lemma of_capture (hd : 2 ≤ Fintype.card d) (E : Coeff K)
    (h : JointSubspace (above j S) (marks E _))
    (σ : ∀ v : S, F →+* closureAt v.val.base) (hσ : ∀ v x, ‖σ v x‖ = v.val.abv x)
    (L : ∀ v : S, Matrix d d (closureAt v.val.base))
    (hL : ∀ v : S, LinearIndependent (closureAt v.val.base) (L v).row)
    (hc : ∀ v i k, Captures E _ (L v i k)) :
    ProductConclusion S (fun v x i => ‖(L v).mulVec (fun k => σ v (x k)) i‖) := by
  have lift_row (w : above j S) : let v := below j S w
      ∃ M : Matrix d d w.val.Completion,
      LinearIndependent w.val.Completion M.row ∧ (∀ i k, M i k ∈ E w.val) ∧
      ∀ (x : d → F) i, ‖M.mulVec (fun k => algebraMap K _ (j (x k))) i‖ =
        ‖(L v).mulVec (fun k => σ v (x k)) i‖ := by
    intro v
    have hb : w.val.base = v.val.base := (w.val.base_comap j).symm
    obtain ⟨τ,hτ,r⟩ := lift j _ hb (σ v) (fun x => (hσ v x).trans (w.val.abv_comap j x))
    choose m hm he using fun i k => hc v i k _ hb τ hτ
    have e : (Matrix.of m).map τ = L v := Matrix.ext he
    refine ⟨Matrix.of m, (map_li_iff _ τ).mp (e.symm ▸ hL v), hm, ?_⟩
    intro x i
    rw [← hτ, τ.map_mulVec, ← e]
    simp only [Function.comp_def, r]
  choose M hli hM happ using lift_row
  exact of_above j S (fun _ _ _ => norm_nonneg _)
    (n := fun w y i => ‖(M w).mulVec (fun k => algebraMap K _ (y k)) i‖) happ
    (h d hd M hli hM)

/-! ## Large Galois stages -/

scoped instance stage_IsGalois (L : Stage) : IsGalois ℚ L := L.isGalois

lemma eventually_mem (x : qbar) :
    ∀ᶠ L : Stage in atTop, x ∈ L.toIntermediateField :=
  (eventually_ge_atTop (.adjoin ℚ {x} : Stage)).mono fun _ =>
    FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp

variable (F) in
lemma eventually_embeds :
    ∀ᶠ L : Stage in atTop, Nonempty (F →+* L) := by
  let f : F →ₐ[ℚ] qbar := IsAlgClosed.lift
  let b := Module.finBasis ℚ F
  filter_upwards [eventually_all.mpr fun i => eventually_mem (f (b i))] with L h
  refine ⟨f.toRingHom.codRestrict L.toIntermediateField fun x => ?_⟩
  rw [← b.sum_repr x]
  change f _ ∈ _
  rw [map_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul, f.commutes, ← Algebra.smul_def]
  exact L.toIntermediateField.smul_mem (h i)

variable {D : Type} [Field D] [CharZero D] [IsAlgClosed D]

lemma eventually_factors (f : F →+* D) :
    ∀ᶠ L : Stage in atTop, ∀ τ : L →+* D, ∃ j : F →+* L, ∀ x, τ (j x) = f x := by
  filter_upwards [eventually_embeds F] with L h τ
  let j : F →+* L := h.some
  obtain ⟨σ,hσ⟩ := Emb.exists_comp_eq j f
  let := τ.toAlgebra
  let a := σ.toRatAlgHom
  refine ⟨(a.restrictNormal L).toRingHom.comp j, fun x =>
    (a.restrictNormal_commutes L (j x)).trans (RingHom.congr_fun hσ x)⟩

lemma eventually_in_image {y : D} (hy : IsAlgebraic ℚ y) :
    ∀ᶠ L : Stage in atTop, ∀ τ : L →+* D, ∃ x, τ x = y := by
  let k := IntermediateField.adjoin ℚ {y}
  let : NumberField k :=
    @NumberField.mk _ _ _ (IntermediateField.adjoin.finiteDimensional hy.isIntegral)
  filter_upwards [eventually_factors (algebraMap k D)] with L h τ
  obtain ⟨j,hj⟩ := h τ
  exact ⟨_, hj ⟨y, IntermediateField.subset_adjoin ℚ _ rfl⟩⟩

lemma eventually_rootI :
    ∀ᶠ L : Stage in atTop, Nonempty (RootI L) :=
  (eventually_mem RootI.QI).mono fun _ h => ⟨⟨⟨_,h⟩,Subtype.ext RootI.QI_sq⟩⟩

/-! ## Descent -/

variable (E : Staged)

lemma eventually_algebraic (b : Option Nat.Primes) {x : closureAt b} (hx : IsAlgebraic ℚ x) :
    ∀ᶠ L : Stage in atTop, ∀ i, Captures (E L i) b x := by
  filter_upwards [eventually_in_image hx] with L h i w hw τ _
  obtain ⟨y,hy⟩ := h (τ.comp (algebraMap L _))
  exact ⟨_, (E L i w).algebraMap_mem y, hy⟩

lemma mem_eventualField (x : ℂ) :
    x ∈ eventualField E ↔ ∀ᶠ L : Stage in atTop, ∀ (i : RootI L) (v : InfinitePlace L),
      (i.equiv v).symm x ∈ E L i (.inf v) := Iff.rfl

lemma qbar_le_eventualField : qbar ≤ eventualField E := by
  intro x hx
  rw [mem_eventualField]
  filter_upwards [eventually_in_image (mem_algebraicClosure_iff.mp hx)] with L h i v
  obtain ⟨y,hy⟩ := h (i.embedding v)
  rw [← hy, ← i.equiv_algebraMap, RingEquiv.symm_apply_apply]
  exact IntermediateField.algebraMap_mem ..

lemma eventually_infinity {x : ℂ} (hx : x ∈ eventualField E)
    (hy : starRingEnd ℂ x ∈ eventualField E) :
    ∀ᶠ L : Stage in atTop, ∀ i, Captures (E L i) none x := by
  rw [mem_eventualField] at hx hy
  filter_upwards [hx,hy] with L h k i w hw τ hτ
  cases w with
  | fin v => cases hw
  | inf v =>
    change _ →+* ℂ at τ
    change ∀ y, ‖τ y‖ = ‖y‖ at hτ
    rcases eq_or_conj (i.equiv v).toRingHom τ
        (fun y => (i.norm_equiv v y).trans (hτ y).symm) with rfl|rfl
    · exact ⟨_, h i v, RingEquiv.apply_symm_apply ..⟩
    refine ⟨_, k i v, ?_⟩
    rw [ComplexEmbedding.conjugate_coe_eq]
    exact (congrArg (starRingEnd ℂ) ((i.equiv v).apply_symm_apply _)).trans
      (Complex.conj_conj x)

variable (hE : P ≤ eventualField E) (hc : ∀ x ∈ P, starRingEnd ℂ x ∈ P)
include hE hc

lemma eventually_captures (b) {x : closureAt b} (hx : x ∈ coeffFieldAt P b) :
    ∀ᶠ L : Stage in atTop, ∀ i, Captures (E L i) b x := by
  cases b with
  | none => exact eventually_infinity E (hE hx) (hE (hc _ hx))
  | some _ => exact eventually_algebraic E _ (mem_algebraicClosure_iff.mp hx)

/-- To establish `ProjectiveAt`, it suffices to have archimedean
coefficient coverage and the joint property over the large fields, for the
marks above the original ones. In particular, if only archimedean places
are marked below then the same restriction suffices above (`above_empty`). -/
theorem descent
    (h : ∀ (L : Stage) (i : RootI L) (j : F →+* L),
      JointSubspace (above j S) (marks (E L i) _)) :
    ProjectiveAt S P := by
  intro d _ hd σ hσ M hM hm
  have he : ∀ᶠ L : Stage in atTop, ∀ v r s i, Captures (E L i) _ (M v r s) :=
    eventually_all.mpr fun v => eventually_all.mpr fun r => eventually_all.mpr fun s =>
      eventually_captures E hE hc _ (hm v r s)
  obtain ⟨L,hL,⟨j⟩,⟨i⟩⟩ := (he.and ((eventually_embeds F).and eventually_rootI)).exists
  exact of_capture j S hd (E L i) (h L i j) σ hσ M hM (fun _ _ _ => hL _ _ _ _)

end Descent
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Projective_Proof
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Subspace theorem for curve periods

Proof of thm:projective by assembling the following inputs.

* Curves supply comparison matrices generating the period field after
  sufficient base extension, equipped with associated arc data
  (`ArcPrimitivesGenerate`).
* Arc data yield loop gates (`ArcLeGate`).
* Swap/bridge/boost/etc., in the form `GateKeyFromArm`, give the key obstruction.
* Geometry and key reduction yield convergence for Betti systems - directly
  in the trivial case, with an algebraic proxy in the general case.
* Frame transfer gives the joint subspace property from this convergence.

We first apply these last two steps just in the trivial case, giving the
algebraic proxy via the polygon theorem. We then apply them unrestricted.
Finally we descend from large number fields using the coefficient coverage.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Descent NumberField

namespace ArmClass

variable (P : ArmClass) {K : Type} [Field K] [NumberField K] (i : RootI K)

lemma joint [GeometryResults] [Reduction]
    (frame : FrameTransfer) (h : KeyFromArm P) (S : Marks K) :
    JointSubspace S ((P.family i).coeff i S) := by
  -- Trivial comparisons also belong to this family.
  have htr : (CmpFamily.trivial K).Converges i S := by
    intro n _ _ c hc
    rw [(CmpFamily.trivial_mem c).mp hc]
    exact Reduction.trivial i S (fun _ _ _ => family_key h (P.family i).one) n
  have joint0 : JointSubspace S ⊥ := by
    intro d _ hd M hli hM
    exact frame i _ S htr d hd M hli
      (fun v k l => (bot_le : (⊥ : LocalCoeff S) ≤ (CmpFamily.trivial K).coeff i S) v (hM v k l))
  obtain ⟨f,g⟩ := GeometryResults.polygon.equivs (⊥ : LocalCoeff S)
  have proxy := g.mp (f.mp joint0)
  exact frame i _ S
    (Reduction.general i S (P.family i)
      (fun _ _ _ _ hc => family_key h hc) proxy)

lemma of_entryField {n : Type} [Fintype n] {c : Comparison K n}
    (hc : (P.family i).mem c) {v : InfinitePlace K} {z : ℂ}
    (hz : z ∈ c.entryField i v) :
    (i.equiv v).symm z ∈ (P.family i).field i (.inf v) := by
  let E := (((P.family i).field i (.inf v)).restrictScalars ℚ).comap
    (i.equiv v).symm.toRingHom.toRatAlgHom
  suffices c.entryField i v ≤ E from this hz
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  change (i.equiv v).symm x ∈ (P.family i).field i (.inf v)
  rcases hx with ⟨y,rfl⟩ | ⟨j,k,rfl⟩
  · rw [← i.equiv_algebraMap, RingEquiv.symm_apply_apply]
    exact IntermediateField.algebraMap_mem ..
  · exact (P.family i).entry_mem i hc (.inf v) j k

lemma captured {z : ℂ} (hz : Generates P z) : z ∈ eventualField P.staged := by
  obtain ⟨k,hk,h⟩ := hz
  rw [mem_eventualField]
  filter_upwards [eventually_factors (algebraMap k ℂ)] with L hL i v
  obtain ⟨f,hf⟩ := hL (i.embedding v)
  obtain ⟨d,_,_,A,hA,hz⟩ := h L i v f hf
  exact P.of_entryField i (family_mem hA) hz

lemma captured_adjoin {z : ℂ} (hz : z ∈ IntermediateField.adjoin qbar {w | Generates P w}) :
    z ∈ eventualField P.staged := by
  let E := IntermediateField.extendScalars (qbar_le_eventualField P.staged)
  have : IntermediateField.adjoin qbar {w | Generates P w} ≤ E :=
    IntermediateField.adjoin_le_iff.mpr fun _ hw => P.captured hw
  exact this hz

end ArmClass

theorem ProjectiveTheorem.assemblyStep
    (gen : ArcPrimitivesGenerate) (gate : Loop.ArcLeGate)
    (key : GateKeyFromArm) [GeometryResults] [Reduction] (frame : FrameTransfer) :
    ProjectiveTheorem := by
  have key' : KeyFromArm ArcPrimitives := KeyFromArm.mono gate key
  have h : PeriodComplex ≤ eventualField ArcPrimitives.staged :=
    fun _ hz => ArcPrimitives.captured_adjoin (gen hz)
  intro K _ _ S
  exact descent S _ h (fun _ => Curves.conj_mem_periodField)
    (fun _ i _ => ArcPrimitives.joint i frame key' _)

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Proofs_PolynomialApproximation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial Approximation -/

section

theorem OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assembled.{«u», «v»} :
    OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assemblyStep.{«u», «v»}

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Approx.RealCore.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Approx.RealCore :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Approx.RealCore.assemblyStep

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Approx.ListsCore.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Approx.ListsCore :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Approx.ListsCore.assemblyStep

theorem OAI.NumberTheory.Transcendence.CurvePeriods.PolygonTheorem.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.PolygonTheorem :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.PolygonTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assembled.{0, 0})

theorem OAI.NumberTheory.Transcendence.CurvePeriods.AdelicBoxTheorem.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.AdelicBoxTheorem :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.AdelicBoxTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assembled.{0, 0})
    (@OAI.NumberTheory.Transcendence.CurvePeriods.PolygonTheorem.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.IntegerEquivalence.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.IntegerEquivalence :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.IntegerEquivalence.assemblyStep

theorem OAI.NumberTheory.Transcendence.CurvePeriods.IntegralBoxTheorem.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.IntegralBoxTheorem :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.IntegralBoxTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.AdelicBoxTheorem.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.IntegerEquivalence.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Approx.RankCore.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Approx.RankCore :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Approx.RankCore.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.IntegralBoxTheorem.assembled)

theorem OAI.NumberTheory.Transcendence.Arith.Gauge.ScalarCover.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Arith.Gauge.ScalarCover.{«u»} :=
  @OAI.NumberTheory.Transcendence.Arith.Gauge.ScalarCover.assemblyStep.{«u»}

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Loop.ArcLeGate.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Loop.ArcLeGate :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Loop.ArcLeGate.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.Gauge.ScalarCover.assembled.{0})

theorem OAI.NumberTheory.Transcendence.CurvePeriods.GeometryResults.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.GeometryResults :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.GeometryResults.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assembled.{0, 0})

theorem OAI.NumberTheory.Transcendence.CurvePeriods.ProjectiveTheorem.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.ProjectiveTheorem :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.ProjectiveTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.ArcPrimitivesGenerate.assembled_q847)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Loop.ArcLeGate.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.GateKeyFromArm.assembled_q847)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.GeometryResults.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Reduction.assembled_q847)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.FrameTransfer.assembled_q847)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.IntegerTheorem.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.IntegerTheorem :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.IntegerTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.ProjectiveTheorem.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.RPInteger.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.RPInteger :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.RPInteger.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.IntegerTheorem.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.IQReal.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.IQReal :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.IQReal.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.RPInteger.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodRank.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodRank :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodRank.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Approx.RankCore.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.IQReal.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodLists.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodLists :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodLists.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Approx.ListsCore.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodRank.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodRealLaw.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodRealLaw :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodRealLaw.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Approx.RealCore.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodLists.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiPeriod.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiPeriod :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiPeriod.assemblyStep

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiHeadline.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiHeadline :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiHeadline.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodRealLaw.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiPeriod.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiTranscendental.assembled_q847)
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_PolynomialApproximation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial approximation and the curve-period subspace theorem -/

section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

theorem Approx.pi_polynomial_approximation : Approx.Headline Real.pi :=
  Approx.PiHeadline.assembled

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_PiApproximation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation

open Filter Polynomial Real

/-- The minimum of |P(π)| for nonzero integer polynomials of degree at most d
and coefficient norm at most H is H^(-d + o(1)). -/
theorem polynomial_approximation_oai (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ d → P.supNorm ≤ H →
        H ^ (-(d : ℝ) - ε) ≤ |aeval π P|) ∧
      ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ d ∧ P.supNorm ≤ H ∧
        |aeval π P| ≤ H ^ (-(d : ℝ) + ε) := by
  have he (P : ℤ[X]) : ‖aeval (π : ℂ) P‖ = |aeval π P| := by
    have h : aeval (π : ℂ) P = (aeval π P : ℝ) :=
      aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) π P
    rw [h, Complex.norm_real, Real.norm_eq_abs]
  have h := (Approx.pi_polynomial_approximation.poly d hd).minResult
  filter_upwards [h.asymptotic ε hε] with H hH
  obtain ⟨lo, P, ⟨hp, hdeg⟩, hn, hi⟩ := hH
  constructor
  · intro Q hQ hQd hQn
    rw [← he]
    exact lo Q ⟨hQ, hQd⟩ hQn
  · exact ⟨P, hp, hdeg, hn, (he P).symm.le.trans hi⟩

end OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation_oai := @OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation_oai
